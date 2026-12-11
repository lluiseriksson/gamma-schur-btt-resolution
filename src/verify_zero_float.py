#!/usr/bin/env python3
"""
Backend B: Pure-stdlib AST-audited zero-float exact-Q verifier for Cycle #68
(Exact Two-Parameter Schur-Monotonicity for Gamma Sums & Refutation of
Brazitikos-Tang-Tkocz arXiv:2602.03058 Remark 4 Conjecture).

ZERO floating-point literals, ZERO float() conversions, ZERO math/numpy/scipy/mpmath.
Every computation runs in exact rational arithmetic (fractions.Fraction).
"""
import ast
import hashlib
import json
import os
from fractions import Fraction


def ast_audit(path: str) -> tuple:
    """Audit this file for zero float literals, zero float() calls, zero numeric third-party imports."""
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    bad_attrs = 0
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                bad_imports += 1
        elif isinstance(node, ast.Attribute) and node.attr in ("as_integer_ratio", "fromhex"):
            bad_attrs += 1
    return (float_lits, float_calls, bad_imports, bad_attrs)


# ---------------------------------------------------------------------------
# Pure-Q univariate & multivariate polynomial arithmetic over Q
# ---------------------------------------------------------------------------
def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] += c
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul(a, b, max_deg=None):
    n = len(a) + len(b) - 1
    if max_deg is not None:
        n = min(n, max_deg + 1)
    res = [Fraction(0)] * n
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if i + j < n and cb != 0:
                res[i + j] += ca * cb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_eval(a, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def poly_deriv(a):
    if len(a) <= 1:
        return [Fraction(0)]
    return [a[i] * i for i in range(1, len(a))]


# ---------------------------------------------------------------------------
# Outward-rounded exact-Q interval arithmetic (QInterval = (lo, hi))
# ---------------------------------------------------------------------------
def q_floor_scale(x: Fraction, scale: int) -> Fraction:
    return Fraction((x.numerator * scale) // x.denominator, scale)


def q_ceil_scale(x: Fraction, scale: int) -> Fraction:
    num = x.numerator * scale
    den = x.denominator
    return Fraction(-((-num) // den), scale)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, "Division by interval containing 0"
    inv_b = (Fraction(1, 1) / b[1], Fraction(1, 1) / b[0])
    return iv_mul(a, inv_b)


def iv_shrink(iv_pair, scale: int = 10 ** 18):
    return (q_floor_scale(iv_pair[0], scale), q_ceil_scale(iv_pair[1], scale))


def q_exp_neg(x: Fraction, terms: int = 80):
    """Exact outward-rounded enclosure of exp(-x) for x >= 0 via alternating Taylor series."""
    assert x >= 0
    # Split x = k * h with h <= 1/2 so alternating series converges instantaneously
    k = int(2 * x) + 1
    h = x / k
    # Alternating series for exp(-h) with h in [0, 1/2]
    s = Fraction(0)
    term = Fraction(1)
    even_sum = Fraction(0)
    odd_sum = Fraction(0)
    # 2*M terms: partial sum ending at odd index is LOWER bound, ending at even index is UPPER bound
    M = max(terms // 2, 20)
    for m in range(2 * M + 1):
        if m % 2 == 0:
            s += term
            if m == 2 * M:
                hi = s
        else:
            s -= term
            if m == 2 * M - 1:
                lo = s
        term = term * h / (m + 1)
    assert Fraction(0) < lo < hi
    # Raise (lo, hi) to power k
    res = (Fraction(1), Fraction(1))
    base = (lo, hi)
    e = k
    while e > 0:
        if e & 1:
            res = iv_shrink(iv_mul(res, base), 10 ** 22)
        base = iv_shrink(iv_mul(base, base), 10 ** 22)
        e >>= 1
    return res


def q_nth_root(val: Fraction, n: int, steps: int = 80):
    """Exact outward-rounded enclosure of val^{1/n} for val > 0 via exact rational bisection."""
    assert val > 0 and n >= 1
    lo = Fraction(0)
    hi = max(Fraction(1), val)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if mid ** n <= val:
            lo = mid
        else:
            hi = mid
    assert lo ** n <= val <= hi ** n
    return (lo, hi)


def q_pi_machin(terms: int = 20):
    """Exact outward-rounded enclosure of pi via Machin's formula pi = 16 atan(1/5) - 4 atan(1/239)."""
    def q_atan_unit(d: int, m_terms: int):
        # atan(1/d) = sum_{k=0}^{inf} (-1)^k / ((2k+1) d^{2k+1})
        s = Fraction(0)
        lo = Fraction(0)
        hi = Fraction(1)
        for k in range(2 * m_terms + 1):
            t = Fraction(1, (2 * k + 1) * (d ** (2 * k + 1)))
            if k % 2 == 0:
                s += t
                if k == 2 * m_terms:
                    hi = s
            else:
                s -= t
                if k == 2 * m_terms - 1:
                    lo = s
        return (lo, hi)

    a1 = q_atan_unit(5, terms)
    a2 = q_atan_unit(239, terms)
    return iv_sub((16 * a1[0], 16 * a1[1]), (4 * a2[0], 4 * a2[1]))


def q_gamma_rational_power_base(num_a: int, den_a: int, base_p: int, base_q: int, taylor_M: int = 120):
    """
    Exact outward-rounded enclosure of Gamma(a) where a = num_a / den_a in (0, 1),
    splitting integral at R = (base_p / base_q)^{den_a} so R^a = (base_p / base_q)^{num_a} is EXACT in Q!

      Gamma(a) = int_0^R t^{a-1} e^{-t} dt + int_R^{inf} t^{a-1} e^{-t} dt.

    Since a - 1 < 0:
      0 < int_R^{inf} t^{a-1} e^{-t} dt <= R^{a-1} e^{-R}.
    And on [0, R]:
      int_0^R t^{a-1} e^{-t} dt = R^a * sum_{m=0}^{inf} (-1)^m R^m / (m! * (a + m)).
    Provided 2*M > R, the alternating series tail is strictly bracketed by partial sums!
    """
    a = Fraction(num_a, den_a)
    assert Fraction(0) < a < Fraction(1)
    r_base = Fraction(base_p, base_q)
    R = r_base ** den_a
    R_pow_a = r_base ** num_a  # EXACT in Q!
    assert 2 * taylor_M > R + 10

    s = Fraction(0)
    term_mag = Fraction(1)  # R^m / m!
    lo_s = Fraction(0)
    hi_s = Fraction(0)
    for m in range(2 * taylor_M + 1):
        contrib = term_mag / (a + m)
        if m % 2 == 0:
            s += contrib
            if m == 2 * taylor_M:
                hi_s = s
        else:
            s -= contrib
            if m == 2 * taylor_M - 1:
                lo_s = s
        term_mag = term_mag * R / (m + 1)
    assert lo_s < hi_s
    main_iv = iv_shrink((R_pow_a * lo_s, R_pow_a * hi_s), 10 ** 18)

    # Tail bound: 0 < tail <= R^{a-1} * exp(-R) = (R^a / R) * exp(-R)
    eR = q_exp_neg(R, terms=40)
    tail_hi = (R_pow_a / R) * eR[1]
    tail_iv = (Fraction(0), q_ceil_scale(tail_hi, 10 ** 18))
    return iv_add(main_iv, tail_iv)


# ---------------------------------------------------------------------------
# Verification modules
# ---------------------------------------------------------------------------
def verify_theorem_1_and_2_algebra() -> dict:
    """Verify ALL algebraic engines of Theorems 1.1 and 1.2 in exact Q."""
    # 1. 4-point Abel summation identity across dense rational grid (v, w, r) and beta in {0,1,2,3,4}
    grid = [Fraction(k, 10) for k in range(1, 10)]
    abel_checks = 0
    for r in [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(9, 10)]:
        for i, v in enumerate(grid):
            for w in grid[: i + 1]:  # 0 < w <= v < 1
                a_pp = (1 + r * v) * (1 + r * w)
                a_pm = (1 + r * v) * (1 - r * w)
                a_mp = (1 - r * v) * (1 + r * w)
                a_mm = (1 - r * v) * (1 - r * w)
                assert a_pp >= a_pm >= a_mp >= a_mm > 0

                def P(x, y):
                    return (x - y) ** 2 * ((x + y) + r * (1 + x * y))

                q_pp = P(v, w) / a_pp
                q_pm = P(v, -w) / a_pm
                q_mp = P(-v, w) / a_mp
                q_mm = P(-v, -w) / a_mm

                # Exact closed-form algebraic identities for partial sums!
                q_pm_mp_formula = (
                    2 * r * (v + w) ** 2 * ((1 - v * v) * (1 - w * w) + v * w * (1 - v * w) * (1 - r * r))
                    / ((1 - r * r * v * v) * (1 - r * r * w * w))
                )
                assert q_pm + q_mp == q_pm_mp_formula
                assert q_pm_mp_formula > 0

                s4_0_formula = (
                    4 * r * (v * v * (1 - v * v) * (1 - r * r * w * w) + w * w * (1 - w * w) * (1 - r * r * v * v))
                    / ((1 - r * r * v * v) * (1 - r * r * w * w))
                )
                assert q_pp + q_pm + q_mp + q_mm == s4_0_formula
                assert s4_0_formula > 0
                assert q_pp >= 0
                assert q_pp + q_pm > 0
                assert q_pp + q_pm + q_mp > 0

                for beta in (0, 1, 2, 3, 5):
                    direct = (
                        (a_pp ** beta) * q_pp
                        + (a_pm ** beta) * q_pm
                        + (a_mp ** beta) * q_mp
                        + (a_mm ** beta) * q_mm
                    )
                    abel = (
                        (a_pp ** beta - a_pm ** beta) * q_pp
                        + (a_pm ** beta - a_mp ** beta) * (q_pp + q_pm)
                        + (a_mp ** beta - a_mm ** beta) * (q_pp + q_pm + q_mp)
                        + (a_mm ** beta) * s4_0_formula
                    )
                    assert direct == abel and abel > 0
                    abel_checks += 1

    # 2. Exact partial-fraction cancellation identity:
    #    (1 - v^2)/(1 + r v) = -v/r + 1/r^2 - (1 - r^2)/(r^2 (1 + r v))
    pf_checks = 0
    for r in [Fraction(1, 7), Fraction(1, 2), Fraction(7, 8)]:
        for v in [Fraction(-3, 4), Fraction(-1, 3), Fraction(0), Fraction(2, 5), Fraction(5, 6)]:
            lhs = (1 - v * v) / (1 + r * v)
            rhs = -v / r + Fraction(1) / (r * r) - (1 - r * r) / (r * r * (1 + r * v))
            assert lhs == rhs
            pf_checks += 1

    # 3. Exact Mobius involution identities v = (r - w)/(1 - r w)
    mobius_checks = 0
    for r in [Fraction(1, 5), Fraction(3, 5), Fraction(9, 10)]:
        for w in [Fraction(1, 10), Fraction(1, 2), Fraction(4, 5)]:
            v = (r - w) / (1 - r * w)
            assert r - v == (1 - r * r) * w / (1 - r * w)
            assert 1 + r * v == (1 + r * r - 2 * r * w) / (1 - r * w)
            assert 1 - v * v == (1 - r * r) * (1 - w * w) / ((1 - r * w) ** 2)
            assert (1 - r * w) ** 2 + r * r * (1 - w * w) == 1 + r * r - 2 * r * w
            h_pos = (1 + r * r - 2 * r * w) / ((1 - r * w) ** 2)
            h_neg = (1 + r * r + 2 * r * w) / ((1 + r * w) ** 2)
            assert h_pos > h_neg
            mobius_checks += 1

    # 4. Exact Kershaw derivative numerator & Remark 2 (n=2) Chebyshev identities
    for gamma in [Fraction(1, 10), Fraction(1, 4), Fraction(2, 5)]:
        for y in [Fraction(1, 2), Fraction(1), Fraction(5)]:
            num = y * (y + 1) - (y + (1 - gamma) / 2) * (y + (1 + gamma) / 2)
            assert num == -(1 - gamma * gamma) / 4 < 0

    return {
        "abel_4pt_checks": abel_checks,
        "partial_fraction_checks": pf_checks,
        "mobius_involution_checks": mobius_checks,
    }


def verify_edgeworth_exact_Q() -> dict:
    """
    Pure exact-Q derivation of the three-term Gamma Edgeworth coefficients c_1(p), c_2(p), c_3(p)
    via formal power series in u = alpha^{-1/2} and z = it, substituting z^{2k} -> prod_{j=0}^{k-1} (p - 2j),
    plus exact two-term cascade asymptotic coefficients a_1 = -11/80 and a_2 = -647/100800.
    """
    def bpoly_mul(A, B, max_u=6):
        out = {}
        for (u1, z1), c1 in A.items():
            for (u2, z2), c2 in B.items():
                if u1 + u2 <= max_u:
                    key = (u1 + u2, z1 + z2)
                    out[key] = out.get(key, Fraction(0)) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}

    def bpoly_add(A, B):
        out = dict(A)
        for k, v in B.items():
            out[k] = out.get(k, Fraction(0)) + v
        return {k: v for k, v in out.items() if v != 0}

    # expo = sum_{m=3}^8 (1/m) u^{m-2} z^m
    expo = {(m - 2, m): Fraction(1, m) for m in range(3, 9)}
    # exp(expo) mod u^7 = sum_{m=0}^6 expo^m / m!
    series = {(0, 0): Fraction(1)}
    cur = {(0, 0): Fraction(1)}
    fact = 1
    for m in range(1, 7):
        cur = bpoly_mul(cur, expo, max_u=6)
        fact *= m
        scaled = {k: v / fact for k, v in cur.items()}
        series = bpoly_add(series, scaled)

    def extract_poly_in_p(u_deg: int):
        res = [Fraction(0)]
        for (du, dz), coeff in series.items():
            if du == u_deg:
                assert dz % 2 == 0, f"Unexpected odd z degree {dz} at u^{u_deg}"
                k = dz // 2
                prod_p = [Fraction(1)]
                for j in range(k):
                    prod_p = poly_mul(prod_p, [Fraction(-2 * j), Fraction(1)])
                res = poly_add(res, [c * coeff for c in prod_p])
        return res

    c1_poly = extract_poly_in_p(2)
    c2_poly = extract_poly_in_p(4)
    c3_poly = extract_poly_in_p(6)

    # Compare against exact factored closed forms:
    # c1(p) = p(p-2)(2p+1)/36
    c1_expected = [c / 36 for c in poly_mul(poly_mul([Fraction(0), Fraction(1)], [Fraction(-2), Fraction(1)]), [Fraction(1), Fraction(2)])]
    assert c1_poly == c1_expected, f"c1 mismatch: {c1_poly} vs {c1_expected}"

    # c2(p) = p(p-2)(p-4)(20 p^3 + 60 p^2 + 7 p - 42)/38880
    fac2 = poly_mul(poly_mul([Fraction(0), Fraction(1)], [Fraction(-2), Fraction(1)]), [Fraction(-4), Fraction(1)])
    cub2 = [Fraction(-42), Fraction(7), Fraction(60), Fraction(20)]
    c2_expected = [c / 38880 for c in poly_mul(fac2, cub2)]
    assert c2_poly == c2_expected, f"c2 mismatch: {c2_poly} vs {c2_expected}"

    # c3(p) = p(p-2)(p-4)(p-6)(280 p^5 + 2100 p^4 + 2590 p^3 - 9135 p^2 - 17882 p - 4224)/146966400
    fac3 = poly_mul(fac2, [Fraction(-6), Fraction(1)])
    quin3 = [Fraction(-4224), Fraction(-17882), Fraction(-9135), Fraction(2590), Fraction(2100), Fraction(280)]
    c3_expected = [c / 146966400 for c in poly_mul(fac3, quin3)]
    assert c3_poly == c3_expected, f"c3 mismatch: {c3_poly} vs {c3_expected}"

    mh = Fraction(-1, 2)
    c1_at_mh = poly_eval(c1_poly, mh)
    c1_p1_mh = poly_eval(poly_deriv(c1_poly), mh)
    c1_p2_mh = poly_eval(poly_deriv(poly_deriv(c1_poly)), mh)
    c2_at_mh = poly_eval(c2_poly, mh)
    c2_p1_mh = poly_eval(poly_deriv(c2_poly), mh)
    c3_at_mh = poly_eval(c3_poly, mh)

    c1_at_m1 = poly_eval(c1_poly, Fraction(-1))
    c2_at_m1 = poly_eval(c2_poly, Fraction(-1))
    c3_at_m1 = poly_eval(c3_poly, Fraction(-1))

    # Cascade equation in eps = 1 / (k + 1/2):
    # c1(-1/2 + a1 eps + a2 eps^2) + 2 eps c2(-1/2 + a1 eps) + 3 eps^2 c3(-1/2) = O(eps^3)
    # eps^1: c1'(-1/2) a1 + 2 c2(-1/2) = 0  => a1 = -2 c2(-1/2) / c1'(-1/2)
    # eps^2: c1'(-1/2) a2 + (1/2) c1''(-1/2) a1^2 + 2 c2'(-1/2) a1 + 3 c3(-1/2) = 0
    a1 = -(2 * c2_at_mh) / c1_p1_mh
    a2 = -(Fraction(1, 2) * c1_p2_mh * a1 * a1 + 2 * c2_p1_mh * a1 + 3 * c3_at_mh) / c1_p1_mh

    assert c1_at_mh == Fraction(0)
    assert c1_p1_mh == Fraction(5, 72)
    assert c1_p2_mh == Fraction(-1, 3)
    assert c2_at_mh == Fraction(11, 2304)
    assert c2_p1_mh == Fraction(-91, 12960)
    assert c3_at_mh == Fraction(403, 725760)
    assert c1_at_m1 == Fraction(-1, 12)
    assert c2_at_m1 == Fraction(1, 288)
    assert c3_at_m1 == Fraction(139, 51840)
    assert a1 == Fraction(-11, 80)
    assert a2 == Fraction(-647, 100800)

    # Exact 5-term second-order n-variable Edgeworth coefficient sum at critical p = -1/2:
    # D (H_6), A*C (H_8), (1/2)B^2 (H_8), (1/2)A^2 B (H_10), (1/24)A^4 (H_12)
    def herm_mom_mh(k):
        prod = Fraction(1)
        for j in range(k):
            prod *= (mh - 2 * j)
        return prod

    crit_terms = [
        Fraction(1, 6) * herm_mom_mh(3),       # -15/16 * mu_6
        Fraction(1, 15) * herm_mom_mh(4),      # +39/16 * mu_3 * mu_5
        Fraction(1, 32) * herm_mom_mh(4),      # +585/512 * mu_4^2
        Fraction(1, 72) * herm_mom_mh(5),      # -1105/256 * mu_3^2 * mu_4
        Fraction(1, 1944) * herm_mom_mh(6),    # +7735/4608 * mu_3^4
    ]
    assert crit_terms == [
        Fraction(-15, 16), Fraction(39, 16), Fraction(585, 512),
        Fraction(-1105, 256), Fraction(7735, 4608),
    ]
    assert sum(crit_terms) == Fraction(11, 2304) == c2_at_mh

    return {
        "c1_coeffs": [str(c) for c in c1_poly],
        "c2_coeffs": [str(c) for c in c2_poly],
        "c3_coeffs": [str(c) for c in c3_poly],
        "c1_at_minus_half": str(c1_at_mh),
        "c1_prime_at_minus_half": str(c1_p1_mh),
        "c1_dprime_at_minus_half": str(c1_p2_mh),
        "c2_at_minus_half": str(c2_at_mh),
        "c2_prime_at_minus_half": str(c2_p1_mh),
        "c3_at_minus_half": str(c3_at_mh),
        "c1_at_minus_one": str(c1_at_m1),
        "c2_at_minus_one": str(c2_at_m1),
        "c3_at_minus_one": str(c3_at_m1),
        "cascade_a1": str(a1),
        "cascade_a2": str(a2),
    }


def verify_exact_Q_refutation_at_minus_4_7() -> dict:
    """
    100% pure exact-Q (zero floats, zero mpmath) refutation of BTT Remark 4 at p = -4/7:
    Proves rigorously in fractions.Fraction that:
      E|X_2|^{-4/7} < E|E - 1|^{-4/7} < E|G|^{-4/7},
    hence ||X_2||_{-4/7} > ||E - 1||_{-4/7} > ||G||_{-4/7}!
    """
    p = Fraction(-4, 7)

    # 1. Enclose Gamma(3/7) using R = (3/2)^7 = 2187/128 ~ 17.086 (so R^{3/7} = 27/8 exact!)
    gam_3_7 = q_gamma_rational_power_base(3, 7, 3, 2, taylor_M=55)

    # 2. Enclose Gamma(3/14) using R = (5/4)^{14} ~ 22.737 (so R^{3/14} = 125/64 exact!)
    gam_3_14 = q_gamma_rational_power_base(3, 14, 5, 4, taylor_M=65)

    # 3. Enclose pi, sqrt(pi), 2^{2/7} = 4^{1/7}, e^{-1}, e^{-2}
    pi_iv = q_pi_machin(terms=16)
    sqrt_pi_lo = q_nth_root(pi_iv[0], 2, steps=60)[0]
    sqrt_pi_hi = q_nth_root(pi_iv[1], 2, steps=60)[1]
    sqrt_pi_iv = (sqrt_pi_lo, sqrt_pi_hi)

    pow_2_2_7 = q_nth_root(Fraction(4), 7, steps=60)  # 2^{2/7}
    pow_2_m2_7 = iv_div((Fraction(1), Fraction(1)), pow_2_2_7)  # 2^{-2/7}

    e_m1 = q_exp_neg(Fraction(1), terms=40)
    e_m2 = q_exp_neg(Fraction(2), terms=40)

    # 4. E|G|^{-4/7} = 2^{-2/7} * Gamma(3/14) / sqrt(pi)
    mG_iv = iv_shrink(iv_div(iv_mul(pow_2_m2_7, gam_3_14), sqrt_pi_iv), 10 ** 14)

    # 5. E|X_1|^{-4/7} = e^{-1} * (sum_{m=0}^inf 1/(m! (p+m+1)) + Gamma(3/7))
    M1 = 30
    s1 = Fraction(0)
    fact = 1
    for m in range(M1 + 1):
        s1 += Fraction(1, fact) / (p + m + 1)
        fact *= (m + 1)
    # Tail <= (1 / ((M1+1)! (p + M1 + 2))) * (1 / (1 - 1/(M1+2)))
    tail1_hi = (Fraction(1, fact) / (p + M1 + 2)) * Fraction(M1 + 2, M1 + 1)
    s1_iv = (q_floor_scale(s1, 10 ** 16), q_ceil_scale(s1 + tail1_hi, 10 ** 16))
    mX1_iv = iv_shrink(iv_mul(e_m1, iv_add(s1_iv, gam_3_7)), 10 ** 14)

    # 6. E|X_2|^{-4/7} = e^{-2} * 2^{2/7} * (4 * sum_{m=0}^inf 2^m/(m! (p+m+1)(p+m+2)) + (2 + p)*Gamma(3/7))
    M2 = 40
    s2 = Fraction(0)
    num2 = 1
    fact2 = 1
    for m in range(M2 + 1):
        s2 += Fraction(num2, fact2) / ((p + m + 1) * (p + m + 2))
        num2 *= 2
        fact2 *= (m + 1)
    tail2_hi = (Fraction(num2, fact2) / ((p + M2 + 2) * (p + M2 + 3))) * Fraction(M2 + 2, M2)
    s2_iv = (q_floor_scale(4 * s2, 10 ** 16), q_ceil_scale(4 * (s2 + tail2_hi), 10 ** 16))
    i1_2_iv = iv_mul(iv_mul(e_m2, pow_2_m2_7), s2_iv)
    g2_term = iv_mul((3 + p, 3 + p), gam_3_7)
    i2_2_iv = iv_mul(iv_mul(e_m2, pow_2_2_7), g2_term)
    mX2_iv = iv_shrink(iv_add(i1_2_iv, i2_2_iv), 10 ** 14)

    # STRICT SEPARATION IN EXACT Q: E|X_2|^{-4/7} < E|E-1|^{-4/7} < E|G|^{-4/7}!
    assert mX2_iv[1] < mX1_iv[0], f"Failed E|X_2| < E|X_1|: {mX2_iv} vs {mX1_iv}"
    assert mX1_iv[1] < mG_iv[0], f"Failed E|X_1| < E|G|: {mX1_iv} vs {mG_iv}"
    gap_2_1 = mX1_iv[0] - mX2_iv[1]
    gap_1_G = mG_iv[0] - mX1_iv[1]
    assert gap_2_1 > Fraction(1, 500)  # > 0.002!
    assert gap_1_G > Fraction(1, 2000)  # > 0.0005!

    def fmt_q(f: Fraction, d: int = 10) -> str:
        scale = 10 ** d
        v = (f.numerator * scale) // f.denominator
        s = str(v).rjust(d + 1, "0")
        return s[:-d] + "." + s[-d:]

    return {
        "p": "-4/7",
        "Gamma_3_7_Q": [fmt_q(gam_3_7[0]), fmt_q(gam_3_7[1])],
        "Gamma_3_14_Q": [fmt_q(gam_3_14[0]), fmt_q(gam_3_14[1])],
        "E_X2_Q": [fmt_q(mX2_iv[0]), fmt_q(mX2_iv[1])],
        "E_X1_Q": [fmt_q(mX1_iv[0]), fmt_q(mX1_iv[1])],
        "E_G_Q": [fmt_q(mG_iv[0]), fmt_q(mG_iv[1])],
        "certified_gap_X1_minus_X2_gt": fmt_q(gap_2_1),
        "certified_gap_G_minus_X1_gt": fmt_q(gap_1_G),
    }


def main():
    audit = ast_audit(__file__)
    assert audit == (0, 0, 0, 0), f"AST zero-float audit FAILED: {audit}"

    alg_report = verify_theorem_1_and_2_algebra()
    edge_report = verify_edgeworth_exact_Q()
    ref_report = verify_exact_Q_refutation_at_minus_4_7()

    report = {
        "status": "PASS",
        "ast_audit": list(audit),
        "theorem_1_2_algebra": alg_report,
        "edgeworth_exact_Q": edge_report,
        "exact_Q_refutation_minus_4_7": ref_report,
    }
    os.makedirs("data", exist_ok=True)
    out_path = "data/cert_c68_zero_float.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    with open(out_path, "rb") as fh:
        h = hashlib.sha256(fh.read()).hexdigest()
    print(f"AST_AUDIT = {audit}")
    print(f"Algebra checks: {alg_report}")
    print(f"Edgeworth exact-Q: c_1(-1/2)={edge_report['c1_at_minus_half']}, c_2(-1/2)={edge_report['c2_at_minus_half']}, c_3(-1/2)={edge_report['c3_at_minus_half']}, a_1={edge_report['cascade_a1']}, a_2={edge_report['cascade_a2']}")
    print(f"EXACT-Q REFUTATION at p=-4/7: E|X_2| in {ref_report['E_X2_Q']} < E|E-1| in {ref_report['E_X1_Q']} < E|G| in {ref_report['E_G_Q']} (gap > {ref_report['certified_gap_X1_minus_X2_gt']})")
    print(f"ALL BACKEND B (ZERO-FLOAT EXACT-Q) CHECKS PASSED! SHA-256 = {h}")


if __name__ == "__main__":
    main()
