# Exact Two-Parameter Schur-Monotonicity for Gamma Sums, Hyperbolic-Tangent Beta-Tilt Contraction, and Refutation of the Brazitikos–Tang–Tkocz Negative-Moment Conjecture

Companion MIT-licensed verification repository for **Lluis Eriksson (2026)**, published on AIRR.SCIENCE at [`ARR-2026-0SZ7P18RBJ8P794V`](https://airr.science/papers/ARR-2026-0SZ7P18RBJ8P794V/), settling two open problems (and resolving the $n=2$ case of a third) posed by Brazitikos, Tang, and Tkocz (*Moments of sums of exponentials, beyond CHS*, [arXiv:2602.03058](https://arxiv.org/abs/2602.03058)):

1. **Theorem 1.1 (Complete Two-Parameter $(q, \alpha)$ Schur-Monotonicity Classification):** For all $\alpha > 0$, $q > 1$, $n \ge 2$, and arbitrary independent nonnegative shifts $Y \ge 0$, the positive Gamma moment functional $M_{p,q}^{(\alpha,Y)}(x) = \mathbb{E}[(Y + \sum_{j=1}^n x_j^{1/q} G_j^{(\alpha)})^p]$ has exact critical exponent $p_{\mathrm{crit}}(\alpha, q) = 2(q-1)\alpha + q$ (strictly Schur-convex for $-\alpha < p < 0$, strictly Schur-concave for $p = 0$ and $0 < p \le p_{\mathrm{crit}}(\alpha,q)$, and non-Schur-monotone on $\mathbb{R}_+^n$ for every $p > p_{\mathrm{crit}}(\alpha,q)$ and every $Y \ge 0$ with $\mathbb{E}[Y^p] < \infty$). At $q = 2$ this yields $p_{\mathrm{crit}}(\alpha, 2) = 2\alpha + 2$, recovering Brazitikos–Tang–Tkocz Theorem 5 ($\alpha = 1, p \le 4$) and Chasapis–Singh–Tkocz (2023) while refuting the Section 4.1 expectation that $p \le 4$ holds for all Gamma shapes when $0 < \alpha < 1$ (e.g., $p_{\mathrm{crit}}(\frac12, 2) = 3$ for PSD real Gaussian quadratic forms) and extending strictly beyond $4$ for $\alpha > 1$ (e.g., $p_{\mathrm{crit}}(2, 2) = 6$). Also includes the complementary $0 < q \le 1$ regime and Corollary 1.1 for Dyson $\beta \in \{1, 2, 4\}$ Wishart trace majorization.
2. **Theorem 1.2 (Hyperbolic-Tangent Mean Bound & Variance Contraction for Power-Tilted Symmetric Beta Laws):** For $d\nu_{\alpha,\beta,r}(v) \propto (1+rv)^\beta(1-v^2)^{\alpha-1}\,dv$ on $[-1,1]$ ($r = \tanh\theta \in (0,1)$, $\alpha > 0$, $\beta \ge 0$), proves $(1-r^2)\operatorname{Cov}_\nu(V, \frac{V}{1+rV}) < \operatorname{Var}_\nu(V)$, $(2\alpha+1)\operatorname{Var}_\nu(V) \le 1 - \mu^2$, and $\mu_{\tanh\theta}(\beta) < \tanh(\frac{\beta\theta}{2\alpha+1})$ via an exact four-point Abel summation identity and Beta Pearson–Stein equation, plus an independent Möbius-involution proof at $\beta = 2\alpha + 1$.
3. **Theorem 1.3 (Uniform All-$p$ Edgeworth Expansion, Universal $p_c = -1/2$, Refutation of Brazitikos–Tang–Tkocz Remark 4, and Two-Term Extremizer Cascade):** $C^1$-uniform all-$p > -1$ higher-order Gamma Edgeworth expansion with exact rational $c_1(p) = \frac{1}{36}p(p-2)(2p+1)$, $c_2(p)$, and $c_3(p)$; general $n$-variable Fourier Edgeworth expansion with sharp $\mu_4$-relative remainder $O_{p,\alpha}(\|x\|_\infty \mu_4(x)) = o_{p,\alpha}(\mu_4(x))$; certified refutation of Remark 4 across $(p_1, -1/2)$ with $p_1 \in [-0.5963274031, -0.5963274030] < p_0 \in [-0.565757231674, -0.565757231673]$ (and pure-$\mathbb{Q}$ refutation at $p = -4/7$); and exact two-term balanced-Gamma cascade asymptotic $p_k = -\frac12 - \frac{11}{80 m} - \frac{647}{100800 m^2} + O(m^{-3})$ ($m = k + \frac12$).
4. **Theorem 1.4 & Proposition 1.5 (Critical-Point Kershaw Dichotomy & Complementary Bounds):** Critical-point Kershaw dichotomy on $[1, 2)$, exact Gaussian domination for all symmetric Gamma sums on $(-1, 2)$, Stirling $L^1$–$L^2$ monotonicity, and complete $n = 2$ resolution of BTT Remark 2 for all real $p \ge 2$.

## Triple-Backend Verification

| Backend | File | Guarantee |
|---|---|---|
| **A (115-bit `mpmath.iv`)** | [`src/verify_mpmath_iv.py`](src/verify_mpmath_iv.py) | Exact positive-series + geometric tail bound (zero quadrature), certifies $p_0$, refutation at $p_0$, 4 rational witnesses, 10 cascade transitions, $p=-1/2$ excess, 1,910-box whole-interval uniqueness & sign covers on $[-1,-1/2]$ + digamma derivatives, 48 Beta-tilt checks |
| **B (Zero-float exact-$\mathbb{Q}$)** | [`src/verify_zero_float.py`](src/verify_zero_float.py) | Pure Python stdlib (`fractions.Fraction`), AST-audited `(0,0,0,0)`, 900 Abel checks, exact $\mathbb{Q}[p]$ Edgeworth derivation of $c_1, c_2, c_3, a_1, a_2$, pure-$\mathbb{Q}$ refutation at $p = -4/7$ |
| **C (Lean 4.36.0 `Init`-only)** | [`lean/GammaSchurBTT.lean`](lean/GammaSchurBTT.lean) | 27 exported algebraic/rational theorems, `-DwarningAsError=true`, **0 `sorryAx`**, **0 `Classical.choice`**, **0 `Lean.ofReduceBool`** |
| **Adversarial suite** | [`tests/test_verification.py`](tests/test_verification.py) | 7/7 `pytest -W error` tests including float-injection, cross-backend overlap, exact 3-term Edgeworth checks, threshold-sharpness, tampered-bracket, and live Lean axiom checks |

## Quick Reproduction

```bash
python -u src/verify_mpmath_iv.py
python -u src/verify_zero_float.py
lean -DwarningAsError=true lean/GammaSchurBTT.lean
pytest -W error -v tests/test_verification.py
```

## License

MIT License (see [`LICENSE`](LICENSE)).
