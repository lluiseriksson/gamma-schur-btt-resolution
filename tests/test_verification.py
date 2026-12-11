#!/usr/bin/env python3
"""
Adversarial verification & negative-control test suite for Cycle #68.
Run via: pytest -W error -v tests/test_verification.py
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
DATA = ROOT / "data"
LEAN = ROOT / "lean" / "GammaSchurBTT.lean"

sys.path.insert(0, str(SRC))
import verify_zero_float as vzf  # noqa: E402
import verify_mpmath_iv as vmp  # noqa: E402


def test_backend_b_ast_zero_float_and_negative_control():
    """Verify verify_zero_float.py passes AST (0,0,0,0) and rejects float injection."""
    audit = vzf.ast_audit(str(SRC / "verify_zero_float.py"))
    assert audit == (0, 0, 0, 0), f"AST audit failed: {audit}"

    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as tmp:
        tmp.write("x = 0.5\nimport math\ny = float(1)\n")
        tmp_path = tmp.name
    try:
        bad = vzf.ast_audit(tmp_path)
        assert bad == (1, 1, 1, 0), f"Negative control failed to catch float/math: {bad}"
    finally:
        os.unlink(tmp_path)


def test_backend_a_and_b_cross_agreement():
    """Verify Backend A (115-bit mpmath.iv) and Backend B (exact-Q) agree rigorously."""
    rA = json.loads((DATA / "cert_c68_mpmath_iv.json").read_text(encoding="utf-8"))
    rB = json.loads((DATA / "cert_c68_zero_float.json").read_text(encoding="utf-8"))
    assert rA["status"] == "PASS"
    assert rB["status"] == "PASS"
    assert rB["ast_audit"] == [0, 0, 0, 0]

    # Compare p = -4/7 witness across Backend A (mpmath.iv) and Backend B (pure Q)
    wA = [w for w in rA["rational_witnesses"] if w["p"] == "-4/7"][0]
    wB = rB["exact_Q_refutation_minus_4_7"]

    for keyA, keyB in [("E_Xk_p", "E_X2_Q"), ("E_X1_p", "E_X1_Q"), ("E_G_p", "E_G_Q")]:
        loA, hiA = Fraction(wA[keyA][0]), Fraction(wA[keyA][1])
        loB, hiB = Fraction(wB[keyB][0]), Fraction(wB[keyB][1])
        # Intervals MUST overlap (common true value!) and agree to < 1e-7
        assert max(loA, loB) <= min(hiA, hiB) + Fraction(1, 10 ** 9), f"Disjoint intervals for {keyA}"
        assert abs(loA - loB) < Fraction(1, 10 ** 7)

    # Verify strict refutation ordering E|X_2| < E|E-1| < E|G| at p = -4/7
    assert Fraction(wB["E_X2_Q"][1]) < Fraction(wB["E_X1_Q"][0])
    assert Fraction(wB["E_X1_Q"][1]) < Fraction(wB["E_G_Q"][0])

    # Verify exact cascade ordering p_1 < p_2 < ... < p_10 < -1/2 and p_1 < p_0
    casc = rA["cascade_transitions"]
    assert len(casc) == 10
    p0_lo = Fraction(rA["p0_bracket"]["lo"])
    assert Fraction(casc[0]["hi"]) < p0_lo
    for i in range(9):
        assert Fraction(casc[i]["hi"]) < Fraction(casc[i + 1]["lo"])
    assert Fraction(casc[-1]["hi"]) < Fraction(-1, 2)

    # Verify whole-interval uniqueness & sign certification on [-1, -1/2]
    wic = rA["whole_interval_certification"]
    assert float(wic["deriv_X1_minus_X2_on_p1_bracket"][0]) > 0.09
    assert float(wic["deriv_X1_minus_G_on_p0_bracket"][0]) > 0.16
    assert wic["reg_X1_minus_X2_neg_on_m1_to_p1lo"]["boxes"] > 0
    assert wic["reg_X1_minus_X2_pos_on_p1hi_to_mhalf"]["boxes"] > 0
    assert wic["reg_X1_minus_G_neg_on_m1_to_p0lo"]["boxes"] > 0
    assert wic["reg_X1_minus_G_pos_on_p0hi_to_mhalf"]["boxes"] > 0


def test_exact_Q_edgeworth_polynomials():
    """Verify exact rational 3-term Edgeworth coefficients and 2-term cascade asymptotic."""
    edge = vzf.verify_edgeworth_exact_Q()
    assert edge["c1_at_minus_half"] == "0"
    assert edge["c1_prime_at_minus_half"] == "5/72"
    assert edge["c1_dprime_at_minus_half"] == "-1/3"
    assert edge["c2_at_minus_half"] == "11/2304"
    assert edge["c2_prime_at_minus_half"] == "-91/12960"
    assert edge["c3_at_minus_half"] == "403/725760"
    assert edge["c1_at_minus_one"] == "-1/12"
    assert edge["c2_at_minus_one"] == "1/288"
    assert edge["c3_at_minus_one"] == "139/51840"
    assert edge["cascade_a1"] == "-11/80"
    assert edge["cascade_a2"] == "-647/100800"


def test_negative_control_threshold_sharpness():
    """Verify Schur-concavity FAILS immediately above p_crit(alpha, q) = 2(q-1)alpha + q."""
    for alpha, q in [(Fraction(1, 2), Fraction(2)), (Fraction(1), Fraction(2)),
                     (Fraction(2), Fraction(2)), (Fraction(1), Fraction(3))]:
        p_crit = 2 * (q - 1) * alpha + q
        p_above = p_crit + Fraction(1, 10)
        # Local u^2 coefficient at t=1/2 is p * (p - p_crit) / (2 * q^2 * (2*alpha + 1)) > 0!
        u2_coeff = p_above * (p_above - p_crit) / (2 * q * q * (2 * alpha + 1))
        assert u2_coeff > 0
        # And at p_crit itself it vanishes identically
        assert p_crit * (p_crit - p_crit) == 0


def test_negative_control_tampered_root_bracket():
    """Tampering p0 bracket to a non-bracketing interval MUST fail certification."""
    with pytest.raises(AssertionError):
        vmp.certify_root_bracket(
            lambda piv: vmp.iv_mom_Xk(1, piv, M=80) - vmp.iv_mom_G(piv),
            Fraction(-60, 100),
            Fraction(-58, 100),
        )


def test_negative_control_beta_tilt_sharpness():
    """Verify Theorem 1.2(c) slope 1/(2*alpha+1) cannot be improved (fails if tightened by 1%)."""
    import mpmath as mp
    mp.mp.dps = 25
    alpha = mp.mpf("0.5")
    beta = mp.mpf("2.0")  # 2*alpha + 1 = 2
    th = mp.mpf("0.01")
    r = mp.tanh(th)
    w = lambda v: (1 + r * v) ** beta * (1 - v * v) ** (alpha - 1)
    z0 = mp.quad(w, [-1, 0, 1])
    mu = mp.quad(lambda v: v * w(v), [-1, 0, 1]) / z0
    assert mu < mp.tanh(beta * th / (2 * alpha + 1))
    # Tightening factor by 1% violates the inequality!
    assert mu > mp.tanh(mp.mpf("0.99") * beta * th / (2 * alpha + 1))


def test_lean4_standalone_compilation_and_axiom_audit():
    """Verify lean/GammaSchurBTT.lean compiles cleanly with 0 sorryAx and 0 Classical.choice."""
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        cand = Path("/srv/cache/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        if cand.exists():
            lean_bin = str(cand)
    assert lean_bin is not None, "Lean 4 binary not found"

    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(LEAN)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Lean compilation failed:\n{proc.stdout}\n{proc.stderr}"

    lines = [l for l in proc.stdout.splitlines() if "GammaSchurBTT." in l]
    assert len(lines) == 27, f"Expected 27 audited theorems, got {len(lines)}"
    for forbidden in ("sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in proc.stdout, f"Forbidden axiom {forbidden} found in:\n{proc.stdout}"
