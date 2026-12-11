#!/usr/bin/env python3
"""
Backend A: 115-bit outward-rounded mpmath.iv interval-arithmetic verifier for
Cycle #68 (Exact Two-Parameter Schur-Monotonicity for Gamma Sums & Refutation
of Brazitikos-Tang-Tkocz arXiv:2602.03058 Remark 4 Conjecture).

All moment evaluations E|X_k|^p for integer k >= 1 use the exact positive-term
series decomposition with explicit rigorous geometric tail bounds (zero black-box
numerical quadrature!).
"""
import hashlib
import json
import os
from fractions import Fraction
import mpmath as mp
from mpmath import iv

iv.dps = 35  # > 115 bits outward-rounded interval arithmetic
mp.mp.dps = 40


def f_lo(x: iv.mpf, digits: int = 15) -> str:
    return mp.nstr(mp.mpf(x.a), digits)


def f_hi(x: iv.mpf, digits: int = 15) -> str:
    return mp.nstr(mp.mpf(x.b), digits)


def iv_frac(f: Fraction) -> iv.mpf:
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_mom_G(p_iv: iv.mpf) -> iv.mpf:
    """Rigorous outward-rounded enclosure of E|G|^p = 2^{p/2} Gamma((p+1)/2) / sqrt(pi)."""
    return (iv.mpf(2) ** (p_iv / 2)) * iv.gamma((p_iv + 1) / 2) / iv.sqrt(iv.pi)


def iv_mom_Xk(k: int, p_iv: iv.mpf, M: int = 120) -> iv.mpf:
    """
    Rigorous outward-rounded enclosure of E|X_k|^p where X_k = (G_k - k)/sqrt(k),
    G_k ~ Gamma(k) (integer k >= 1), and p > -1.

    Exact decomposition:
      E|X_k|^p = I1_norm + I2_norm
    where:
      I1_norm = e^{-k} * k^{k + p/2} * sum_{m=0}^{inf} (k^m / m!) / prod_{r=1}^k (p + m + r)
      I2_norm = e^{-k} * Gamma(p + 1) / ((k-1)! * k^{p/2}) * sum_{j=0}^{k-1} C(k-1,j) k^{k-1-j} prod_{r=1}^j (p + r)
    """
    assert k >= 1
    assert M + 2 > k, f"Need M + 2 > k (got M={M}, k={k})"
    assert mp.mpf(p_iv.a) > -1, "Need p > -1"

    k_iv = iv.mpf(k)
    ek = iv.exp(-k_iv)

    s1 = iv.mpf(0)
    k_pow_over_fact = iv.mpf(1)
    for m in range(M + 1):
        denom = iv.mpf(1)
        for r in range(1, k + 1):
            denom *= (p_iv + m + r)
        s1 += k_pow_over_fact / denom
        k_pow_over_fact *= k_iv / (m + 1)

    denom_next = iv.mpf(1)
    for r in range(1, k + 1):
        denom_next *= (p_iv + (M + 1) + r)
    geom_factor = iv.mpf(1) / (iv.mpf(1) - k_iv / (M + 2))
    tail_hi = (k_pow_over_fact / denom_next) * geom_factor
    tail_iv = iv.mpf([0, mp.mpf(tail_hi.b)])

    i1_norm = ek * (k_iv ** (k_iv + p_iv / 2)) * (s1 + tail_iv)

    s2 = iv.mpf(0)
    poch = iv.mpf(1)
    binom = 1
    for j in range(k):
        term = iv.mpf(binom) * (k_iv ** (k - 1 - j)) * poch
        s2 += term
        poch *= (p_iv + (j + 1))
        binom = binom * (k - 1 - j) // (j + 1)

    fact_km1 = 1
    for j in range(2, k):
        fact_km1 *= j
    i2_norm = ek * iv.gamma(p_iv + 1) / (iv.mpf(fact_km1) * (k_iv ** (p_iv / 2))) * s2

    return i1_norm + i2_norm


def iv_reg_mom_G(p_iv: iv.mpf) -> iv.mpf:
    """Pole-free enclosure of (p + 1) * E|G|^p = 2^{p/2 + 1} Gamma((p + 3)/2) / sqrt(pi) on [-1, 0]."""
    return (iv.mpf(2) ** (p_iv / 2 + 1)) * iv.gamma((p_iv + 3) / 2) / iv.sqrt(iv.pi)


def iv_reg_mom_Xk(k: int, p_iv: iv.mpf, M: int = 100) -> iv.mpf:
    """
    Pole-free outward-rounded enclosure of (p + 1) * E|X_k|^p valid on ALL of [-1, 0]
    (including the closed endpoint p = -1!).
    """
    assert k >= 1 and M + 2 > k
    assert mp.mpf(p_iv.a) >= -1 and mp.mpf(p_iv.b) <= 0
    k_iv = iv.mpf(k)
    ek = iv.exp(-k_iv)

    # m = 0 term of (p + 1) * I1_norm: (p + 1) cancels the r = 1 factor identically!
    denom0 = iv.mpf(1)
    for r in range(2, k + 1):
        denom0 *= (p_iv + r)
    s1_m0 = iv.mpf(1) / denom0

    # m >= 1 terms of I1_norm (pole-free since p + m + r >= 1)
    s1_rest = iv.mpf(0)
    k_pow_over_fact = k_iv  # m = 1: k^1 / 1!
    for m in range(1, M + 1):
        denom = iv.mpf(1)
        for r in range(1, k + 1):
            denom *= (p_iv + m + r)
        s1_rest += k_pow_over_fact / denom
        k_pow_over_fact *= k_iv / (m + 1)

    denom_next = iv.mpf(1)
    for r in range(1, k + 1):
        denom_next *= (p_iv + (M + 1) + r)
    geom_factor = iv.mpf(1) / (iv.mpf(1) - k_iv / (M + 2))
    tail_hi = (k_pow_over_fact / denom_next) * geom_factor
    tail_iv = iv.mpf([0, mp.mpf(tail_hi.b)])

    reg_i1 = ek * (k_iv ** (k_iv + p_iv / 2)) * (s1_m0 + (p_iv + 1) * (s1_rest + tail_iv))

    # (p + 1) * I2_norm: uses (p + 1) * Gamma(p + 1) = Gamma(p + 2), pole-free on [-1, 0]
    s2 = iv.mpf(0)
    poch = iv.mpf(1)
    binom = 1
    for j in range(k):
        s2 += iv.mpf(binom) * (k_iv ** (k - 1 - j)) * poch
        poch *= (p_iv + (j + 1))
        binom = binom * (k - 1 - j) // (j + 1)

    fact_km1 = 1
    for j in range(2, k):
        fact_km1 *= j
    reg_i2 = ek * iv.gamma(p_iv + 2) / (iv.mpf(fact_km1) * (k_iv ** (p_iv / 2))) * s2

    return reg_i1 + reg_i2


def iv_digamma(z_iv: iv.mpf, N: int = 50) -> iv.mpf:
    """
    Rigorous outward-rounded digamma psi(z) for z > 0 using exact recurrence +
    alternating Bernoulli enveloping series:
      log(x) - 1/(2x) - 1/(12x^2) < psi(x) < log(x) - 1/(2x) - 1/(12x^2) + 1/(120x^4).
    """
    assert mp.mpf(z_iv.a) > 0
    x = z_iv + N
    rem_hi = iv.mpf(1) / (iv.mpf(120) * (x ** 4))
    rem_iv = iv.mpf([0, mp.mpf(rem_hi.b)])
    psi_x = iv.log(x) - iv.mpf(1) / (2 * x) - iv.mpf(1) / (12 * (x ** 2)) + rem_iv
    harm = iv.mpf(0)
    for j in range(N):
        harm += iv.mpf(1) / (z_iv + j)
    return psi_x - harm


def iv_dmom_G_dp(p_iv: iv.mpf) -> iv.mpf:
    """Rigorous outward-rounded d/dp E|G|^p for p > -1."""
    mg = iv_mom_G(p_iv)
    return mg * (iv.log(iv.mpf(2)) + iv_digamma((p_iv + 1) / 2)) / 2


def iv_dmom_Xk_dp(k: int, p_iv: iv.mpf, M: int = 100) -> iv.mpf:
    """Rigorous outward-rounded d/dp E|X_k|^p for k in {1, 2} and p > -1."""
    assert k in (1, 2) and M + 2 > k
    assert mp.mpf(p_iv.a) > -1
    k_iv = iv.mpf(k)
    ek = iv.exp(-k_iv)
    logk = iv.log(k_iv)

    # Differentiate I1_norm = e^{-k} k^{k + p/2} * S1(p)
    s1 = iv.mpf(0)
    ds1 = iv.mpf(0)  # positive sum representing -S1'(p)
    kf = iv.mpf(1)
    for m in range(M + 1):
        denom = iv.mpf(1)
        hsum = iv.mpf(0)
        for r in range(1, k + 1):
            denom *= (p_iv + m + r)
            hsum += iv.mpf(1) / (p_iv + m + r)
        term = kf / denom
        s1 += term
        ds1 += term * hsum
        kf *= k_iv / (m + 1)

    denom_next = iv.mpf(1)
    for r in range(1, k + 1):
        denom_next *= (p_iv + (M + 1) + r)
    geom_factor = iv.mpf(1) / (iv.mpf(1) - k_iv / (M + 2))
    tail_s1_hi = (kf / denom_next) * geom_factor
    tail_s1_iv = iv.mpf([0, mp.mpf(tail_s1_hi.b)])
    tail_ds1_hi = tail_s1_hi * (k_iv / (p_iv + M + 2))
    tail_ds1_iv = iv.mpf([0, mp.mpf(tail_ds1_hi.b)])

    pref1 = ek * (k_iv ** (k_iv + p_iv / 2))
    di1 = pref1 * ((logk / 2) * (s1 + tail_s1_iv) - (ds1 + tail_ds1_iv))

    # Differentiate I2_norm
    gp1 = iv.gamma(p_iv + 1)
    psi_p1 = iv_digamma(p_iv + 1)
    if k == 1:
        di2 = ek * gp1 * psi_p1
    else:
        # I2(2, p) = e^{-2} Gamma(p+1) 2^{-p/2} (p + 3)
        di2 = ek * gp1 * (k_iv ** (-p_iv / 2)) * ((p_iv + 3) * (psi_p1 - logk / 2) + 1)

    return di1 + di2


def certify_sign_on_interval(fn, lo_f: Fraction, hi_f: Fraction, sign: int, max_boxes: int = 4096) -> dict:
    """
    Rigorous adaptive-bisection interval-arithmetic certification that
      sign * fn(p) > 0  for EVERY real p in [lo_f, hi_f].
    """
    assert sign in (1, -1) and lo_f < hi_f
    stack = [(lo_f, hi_f)]
    boxes = 0
    total_width = Fraction(0)
    min_margin = None
    while stack:
        a, b = stack.pop()
        p_iv = iv.mpf([mp.mpf(iv_frac(a).a), mp.mpf(iv_frac(b).b)])
        val = fn(p_iv)
        margin = mp.mpf(val.a) if sign == 1 else -mp.mpf(val.b)
        if margin > 0:
            boxes += 1
            total_width += (b - a)
            if min_margin is None or margin < min_margin:
                min_margin = margin
        else:
            assert boxes + len(stack) + 2 <= max_boxes, f"Exceeded max_boxes={max_boxes} on [{a}, {b}]"
            mid = (a + b) / 2
            stack.append((mid, b))
            stack.append((a, mid))
    assert total_width == hi_f - lo_f
    return {
        "lo": str(lo_f),
        "hi": str(hi_f),
        "sign": sign,
        "boxes": boxes,
        "min_margin_lo": mp.nstr(min_margin, 10),
    }


def mp_mom_Xk(k: int, p, M: int = 120):
    p = mp.mpf(p)
    k_mp = mp.mpf(k)
    ek = mp.exp(-k_mp)
    s1 = mp.mpf(0)
    kf = mp.mpf(1)
    for m in range(M + 1):
        denom = mp.mpf(1)
        for r in range(1, k + 1):
            denom *= (p + m + r)
        s1 += kf / denom
        kf *= k_mp / (m + 1)
    i1 = ek * (k_mp ** (k_mp + p / 2)) * s1
    s2 = mp.mpf(0)
    poch = mp.mpf(1)
    binom = 1
    for j in range(k):
        s2 += binom * (k_mp ** (k - 1 - j)) * poch
        poch *= (p + j + 1)
        binom = binom * (k - 1 - j) // (j + 1)
    i2 = ek * mp.gamma(p + 1) / (mp.factorial(k - 1) * (k_mp ** (p / 2))) * s2
    return i1 + i2


def mp_mom_G(p):
    p = mp.mpf(p)
    return (mp.mpf(2) ** (p / 2)) * mp.gamma((p + 1) / 2) / mp.sqrt(mp.pi)


def certify_root_bracket(fn, lo_f: Fraction, hi_f: Fraction) -> dict:
    v_lo = fn(iv_frac(lo_f))
    v_hi = fn(iv_frac(hi_f))
    ok = (mp.mpf(v_lo.b) < 0 and mp.mpf(v_hi.a) > 0) or (mp.mpf(v_lo.a) > 0 and mp.mpf(v_hi.b) < 0)
    assert ok, f"Sign change failed: lo={v_lo}, hi={v_hi}"
    return {
        "lo": str(lo_f),
        "hi": str(hi_f),
        "lo_dec": mp.nstr(mp.mpf(lo_f.numerator) / lo_f.denominator, 15),
        "hi_dec": mp.nstr(mp.mpf(hi_f.numerator) / hi_f.denominator, 15),
        "val_lo": [f_lo(v_lo, 12), f_hi(v_lo, 12)],
        "val_hi": [f_lo(v_hi, 12), f_hi(v_hi, 12)],
    }


def find_rational_bracket(fn_mp, guess: float, digits: int = 10):
    root = mp.findroot(fn_mp, mp.mpf(str(guess)))
    scale = 10 ** digits
    n_lo = int(mp.floor(root * scale))
    return root, Fraction(n_lo, scale), Fraction(n_lo + 1, scale)


def main():
    report = {"status": "PASS", "iv_dps": iv.dps}

    # 1. Certify p0 where E|E-1|^{p0} = E|G|^{p0}
    p0_root, p0_lo, p0_hi = find_rational_bracket(
        lambda p: mp_mom_Xk(1, p, 100) - mp_mom_G(p), -0.565757, digits=12
    )
    p0_cert = certify_root_bracket(lambda piv: iv_mom_Xk(1, piv, M=80) - iv_mom_G(piv), p0_lo, p0_hi)
    report["p0_bracket"] = p0_cert
    print(f"Certified p0 in [{p0_cert['lo_dec']}, {p0_cert['hi_dec']}]")

    # 2. Certify strict refutation at p0 across [p0_lo, p0_hi]
    p0_iv = iv.mpf([mp.mpf(iv_frac(p0_lo).a), mp.mpf(iv_frac(p0_hi).b)])
    m1_p0 = iv_mom_Xk(1, p0_iv, M=100)
    m2_p0 = iv_mom_Xk(2, p0_iv, M=120)
    mg_p0 = iv_mom_G(p0_iv)
    gap_vs_1 = m1_p0 - m2_p0
    gap_vs_G = mg_p0 - m2_p0
    assert mp.mpf(gap_vs_1.a) > 0 and mp.mpf(gap_vs_G.a) > 0
    n1_p0 = m1_p0 ** (iv.mpf(1) / p0_iv)
    n2_p0 = m2_p0 ** (iv.mpf(1) / p0_iv)
    ng_p0 = mg_p0 ** (iv.mpf(1) / p0_iv)
    norm_gap_1 = n2_p0 - n1_p0
    norm_gap_G = n2_p0 - ng_p0
    assert mp.mpf(norm_gap_1.a) > 0 and mp.mpf(norm_gap_G.a) > 0
    report["refutation_at_p0"] = {
        "E_X1_p0": [f_lo(m1_p0, 15), f_hi(m1_p0, 15)],
        "E_G_p0": [f_lo(mg_p0, 15), f_hi(mg_p0, 15)],
        "E_X2_p0": [f_lo(m2_p0, 15), f_hi(m2_p0, 15)],
        "moment_gap_vs_X1_lo": f_lo(gap_vs_1, 12),
        "moment_gap_vs_G_lo": f_lo(gap_vs_G, 12),
        "norm_X1_p0": [f_lo(n1_p0, 15), f_hi(n1_p0, 15)],
        "norm_G_p0": [f_lo(ng_p0, 15), f_hi(ng_p0, 15)],
        "norm_X2_p0": [f_lo(n2_p0, 15), f_hi(n2_p0, 15)],
        "norm_gain_vs_X1_lo": f_lo(norm_gap_1, 12),
        "norm_gain_vs_G_lo": f_lo(norm_gap_G, 12),
    }
    print(f"Certified REFUTATION at p0: E|E-1|^p0 - E|X_2|^p0 >= {f_lo(gap_vs_1, 10)}, "
          f"||X_2||_p0 - ||G||_p0 >= {f_lo(norm_gap_G, 10)}")

    # 3. Rational witnesses across (p1, -1/2)
    rational_witnesses = []
    for p_rat, k_wit in [(Fraction(-4, 7), 2), (Fraction(-17, 30), 2), (Fraction(-11, 20), 3), (Fraction(-13, 25), 10)]:
        p_iv = iv_frac(p_rat)
        M_use = max(120, 4 * k_wit + 60)
        m1 = iv_mom_Xk(1, p_iv, M=100)
        mg = iv_mom_G(p_iv)
        mk = iv_mom_Xk(k_wit, p_iv, M=M_use)
        diff_1 = m1 - mk
        diff_g = mg - mk
        assert mp.mpf(diff_1.a) > 0 and mp.mpf(diff_g.a) > 0
        n1 = m1 ** (iv.mpf(1) / p_iv)
        ng = mg ** (iv.mpf(1) / p_iv)
        nk = mk ** (iv.mpf(1) / p_iv)
        gain_1 = nk - n1
        gain_g = nk - ng
        assert mp.mpf(gain_1.a) > 0 and mp.mpf(gain_g.a) > 0
        min_mom_gap = min(mp.mpf(diff_1.a), mp.mpf(diff_g.a))
        min_norm_gain = min(mp.mpf(gain_1.a), mp.mpf(gain_g.a))
        rational_witnesses.append({
            "p": str(p_rat),
            "p_dec": f"{float(p_rat):.8f}",
            "k": k_wit,
            "E_X1_p": [f_lo(m1, 14), f_hi(m1, 14)],
            "E_G_p": [f_lo(mg, 14), f_hi(mg, 14)],
            "E_Xk_p": [f_lo(mk, 14), f_hi(mk, 14)],
            "moment_gap_lo": mp.nstr(min_mom_gap, 10),
            "norm_gain_lo": mp.nstr(min_norm_gain, 10),
        })
        print(f"Witness p={str(p_rat):>6s}, k={k_wit:2d}: mom_gap >= {mp.nstr(min_mom_gap, 8)}, norm_gain >= {mp.nstr(min_norm_gain, 8)}")
    report["rational_witnesses"] = rational_witnesses

    # 4. Certify the first 10 cascade transitions p_1 < p_2 < ... < p_10 < -1/2
    cascade = []
    for k in range(1, 11):
        M_use = max(120, 4 * (k + 1) + 60)
        guess = -0.5 - 11.0 / (80.0 * (k + 0.5)) if k > 1 else -0.5963274
        root, lo_f, hi_f = find_rational_bracket(
            lambda p, kk=k, MM=M_use: mp_mom_Xk(kk, p, MM) - mp_mom_Xk(kk + 1, p, MM),
            guess,
            digits=10,
        )
        cert = certify_root_bracket(
            lambda piv, kk=k, MM=M_use: iv_mom_Xk(kk, piv, MM) - iv_mom_Xk(kk + 1, piv, MM),
            lo_f,
            hi_f,
        )
        asym = -0.5 - 11.0 / (80.0 * (k + 0.5))
        cert["k"] = k
        cert["asymptotic_approx"] = f"{asym:.10f}"
        cert["k_half_times_gap"] = mp.nstr((k + mp.mpf('0.5')) * (-mp.mpf('0.5') - root), 8)
        cascade.append(cert)
        print(f"p_{k:2d} in [{cert['lo_dec']}, {cert['hi_dec']}] | (k+1/2)*(-1/2 - p_k) = {cert['k_half_times_gap']} (limit 11/80 = 0.1375)")
    report["cascade_transitions"] = cascade

    for i in range(len(cascade) - 1):
        assert Fraction(cascade[i]["hi"]) < Fraction(cascade[i + 1]["lo"])
    assert Fraction(cascade[-1]["hi"]) < Fraction(-1, 2)
    assert Fraction(cascade[0]["hi"]) < p0_lo

    # 5. Certify p = -1/2 positive excess E|X_k|^{-1/2} > E|G|^{-1/2}
    p_half = iv_frac(Fraction(-1, 2))
    mg_half = iv_mom_G(p_half)
    half_checks = []
    for k in [1, 2, 3, 5, 10, 20]:
        M_use = max(140, 4 * k + 80)
        mk = iv_mom_Xk(k, p_half, M=M_use)
        excess = mk / mg_half - 1
        assert mp.mpf(excess.a) > 0
        scaled = (iv.mpf(k) ** 2) * excess
        half_checks.append({
            "k": k,
            "k2_rel_excess": [f_lo(scaled, 10), f_hi(scaled, 10)],
        })
        print(f"p=-1/2 | k={k:2d} | k^2*(E|X_k|^(-1/2)/E|G|^(-1/2) - 1) in [{f_lo(scaled, 8)}, {f_hi(scaled, 8)}]")
    report["p_minus_half_excess"] = half_checks

    # 6. Independent 40-digit numerical cross-check of Theorem 1.2 (Hyperbolic-Tangent Mean Bound & Variance Contraction)
    beta_tilt_checks = []
    for alpha_f in [Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(2, 1)]:
        for beta_f in [Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(5, 1)]:
            for th_f in [Fraction(1, 4), Fraction(1, 1), Fraction(2, 1)]:
                a_mp = mp.mpf(alpha_f.numerator) / alpha_f.denominator
                b_mp = mp.mpf(beta_f.numerator) / beta_f.denominator
                th_mp = mp.mpf(th_f.numerator) / th_f.denominator
                r_mp = mp.tanh(th_mp)
                def w(v): return ((1 + r_mp * v) / (1 + r_mp)) ** b_mp * (1 - v * v) ** (a_mp - 1)
                z0 = mp.quad(w, [-1, 0, 1])
                mu = mp.quad(lambda v: v * w(v), [-1, 0, 1]) / z0
                m2 = mp.quad(lambda v: v * v * w(v), [-1, 0, 1]) / z0
                var = m2 - mu * mu
                rhs_mu = mp.tanh(b_mp * th_mp / (2 * a_mp + 1))
                rhs_var = (1 - mu * mu) / (2 * a_mp + 1)
                assert mu < rhs_mu and var < rhs_var
                beta_tilt_checks.append({
                    "alpha": str(alpha_f),
                    "beta": str(beta_f),
                    "theta": str(th_f),
                    "mean_margin": mp.nstr(rhs_mu - mu, 8),
                    "var_margin": mp.nstr(rhs_var - var, 8),
                })
    report["beta_tilt_crosschecks_count"] = len(beta_tilt_checks)
    report["beta_tilt_min_mean_margin"] = min(float(x["mean_margin"]) for x in beta_tilt_checks)
    report["beta_tilt_min_var_margin"] = min(float(x["var_margin"]) for x in beta_tilt_checks)
    print(f"Beta-tilt cross-checks: {len(beta_tilt_checks)}/48 PASSED "
          f"(min mean margin={report['beta_tilt_min_mean_margin']:.3e}, min var margin={report['beta_tilt_min_var_margin']:.3e})")

    # 7. Whole-interval rigorous certification of uniqueness of p1 and p0 on (-1, -1/2]
    #    and uniform strict refutation sign on ALL of (p1, p0] and (p0, -1/2].
    p1_lo = Fraction(cascade[0]["lo"])
    p1_hi = Fraction(cascade[0]["hi"])
    p1_iv = iv.mpf([mp.mpf(iv_frac(p1_lo).a), mp.mpf(iv_frac(p1_hi).b)])

    # 7a. Derivative sign on [p1_lo, p1_hi] and [p0_lo, p0_hi] -> strict uniqueness inside brackets
    d_x1_x2_at_p1 = iv_dmom_Xk_dp(1, p1_iv, M=80) - iv_dmom_Xk_dp(2, p1_iv, M=90)
    assert mp.mpf(d_x1_x2_at_p1.a) > 0, f"Derivative at p1 failed: {d_x1_x2_at_p1}"
    d_x1_g_at_p0 = iv_dmom_Xk_dp(1, p0_iv, M=80) - iv_dmom_G_dp(p0_iv)
    assert mp.mpf(d_x1_g_at_p0.a) > 0, f"Derivative at p0 failed: {d_x1_g_at_p0}"

    # 7b. Pole-free (p+1)*diff sign sweeps covering ALL of [-1, -1/2] outside the two tiny brackets
    reg_diff_12 = lambda piv: iv_reg_mom_Xk(1, piv, M=65) - iv_reg_mom_Xk(2, piv, M=75)
    reg_diff_1g = lambda piv: iv_reg_mom_Xk(1, piv, M=65) - iv_reg_mom_G(piv)

    c_12_left = certify_sign_on_interval(reg_diff_12, Fraction(-1, 1), p1_lo, sign=-1)
    c_12_right = certify_sign_on_interval(reg_diff_12, p1_hi, Fraction(-1, 2), sign=+1)
    c_1g_left = certify_sign_on_interval(reg_diff_1g, Fraction(-1, 1), p0_lo, sign=-1)
    c_1g_right = certify_sign_on_interval(reg_diff_1g, p0_hi, Fraction(-1, 2), sign=+1)

    report["whole_interval_certification"] = {
        "deriv_X1_minus_X2_on_p1_bracket": [f_lo(d_x1_x2_at_p1, 10), f_hi(d_x1_x2_at_p1, 10)],
        "deriv_X1_minus_G_on_p0_bracket": [f_lo(d_x1_g_at_p0, 10), f_hi(d_x1_g_at_p0, 10)],
        "reg_X1_minus_X2_neg_on_m1_to_p1lo": c_12_left,
        "reg_X1_minus_X2_pos_on_p1hi_to_mhalf": c_12_right,
        "reg_X1_minus_G_neg_on_m1_to_p0lo": c_1g_left,
        "reg_X1_minus_G_pos_on_p0hi_to_mhalf": c_1g_right,
    }
    print(f"Whole-interval uniqueness & sign certification PASSED:")
    print(f"  d/dp(E|X1|^p - E|X2|^p) on p1 bracket >= {f_lo(d_x1_x2_at_p1, 8)} (>0)")
    print(f"  d/dp(E|X1|^p - E|G|^p)  on p0 bracket >= {f_lo(d_x1_g_at_p0, 8)} (>0)")
    print(f"  (p+1)(E|X1|^p - E|X2|^p) < 0 on [-1, p1_lo]: {c_12_left['boxes']} boxes, margin >= {c_12_left['min_margin_lo']}")
    print(f"  (p+1)(E|X1|^p - E|X2|^p) > 0 on [p1_hi, -1/2]: {c_12_right['boxes']} boxes, margin >= {c_12_right['min_margin_lo']}")
    print(f"  (p+1)(E|X1|^p - E|G|^p)  < 0 on [-1, p0_lo]: {c_1g_left['boxes']} boxes, margin >= {c_1g_left['min_margin_lo']}")
    print(f"  (p+1)(E|X1|^p - E|G|^p)  > 0 on [p0_hi, -1/2]: {c_1g_right['boxes']} boxes, margin >= {c_1g_right['min_margin_lo']}")

    os.makedirs("data", exist_ok=True)
    out_path = "data/cert_c68_mpmath_iv.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    with open(out_path, "rb") as f:
        h = hashlib.sha256(f.read()).hexdigest()
    print(f"ALL BACKEND A (mpmath.iv 115-bit) CHECKS PASSED! SHA-256 = {h}")


if __name__ == "__main__":
    main()
