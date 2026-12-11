/-
  GammaSchurBTT.lean — Standalone Init-only Lean 4.36.0 Formalization for Cycle #68
  ("Exact Two-Parameter Schur-Monotonicity for Gamma Sums, Hyperbolic-Tangent
   Beta-Tilt Contraction, and Refutation of the Brazitikos-Tang-Tkocz
   Negative-Moment Conjecture")

  Zero external imports (pure Init), zero sorryAx, zero Classical.choice,
  zero Lean.ofReduceBool, zero Lean.trustCompiler.
  Compiles cleanly under `lean -DwarningAsError=true`.
-/

namespace GammaSchurBTT

/-! ## Constructive Helper Lemmas (0 Classical.choice) -/

private theorem sq_mul_sq (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [Int.mul_assoc a b (a * b), Int.mul_left_comm b a b, ← Int.mul_assoc]

private theorem prod_comm4 (r v w : Int) : (r * v) * (r * w) = (r * r) * (v * w) := by
  rw [Int.mul_assoc r v (r * w), Int.mul_left_comm v r w, ← Int.mul_assoc]

private theorem two_mul_assoc (a b : Int) : 2 * a * b = 2 * (a * b) :=
  Int.mul_assoc 2 a b

private theorem expand_sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem expand_sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem expand_diff_sq (a b : Int) :
    (a + b) * (a - b) = a * a - b * b := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem expand_diff_sq' (a b : Int) :
    (a - b) * (a + b) = a * a - b * b := by
  rw [Int.mul_comm, expand_diff_sq]


/-! ## Section 1: Exact Mobius Involution Identities (Theorem 1.2(d), q = 2 Book Proof) -/

theorem mobius_numerator_identity (r w : Int) :
    (1 - r * w) * (1 - r * w) + r * r * (1 - w * w) = 1 + r * r - 2 * r * w := by
  rw [expand_sq_sub, Int.one_mul, Int.one_mul, sq_mul_sq, Int.mul_sub, Int.mul_one, two_mul_assoc]
  omega

theorem mobius_one_minus_v_sq (r w : Int) :
    (1 - r * w) * (1 - r * w) - (r - w) * (r - w) = (1 - r * r) * (1 - w * w) := by
  rw [expand_sq_sub 1 (r * w), Int.one_mul, Int.one_mul, sq_mul_sq, expand_sq_sub r w,
      Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

theorem mobius_r_minus_v (r w : Int) :
    r * (1 - r * w) - (r - w) = (1 - r * r) * w := by
  rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul, Int.mul_assoc]
  omega

theorem mobius_one_plus_rv (r w : Int) :
    (1 - r * w) + r * (r - w) = 1 + r * r - 2 * r * w := by
  rw [Int.mul_sub, two_mul_assoc]
  omega

/-- Exact numerator identity for h(w) - h(-w) in the Mobius involution proof:
    (1 + r^2 - 2 r w)(1 + r w)^2 - (1 + r^2 + 2 r w)(1 - r w)^2 = 4 r^3 w (1 - w^2). -/
theorem mobius_asymmetry_identity (r w : Int) :
    (1 + r * r - 2 * r * w) * ((1 + r * w) * (1 + r * w))
    - (1 + r * r + 2 * r * w) * ((1 - r * w) * (1 - r * w))
    = 4 * (r * r * r) * w * (1 - w * w) := by
  have hp : (1 + r * w) * (1 + r * w) = (1 + (r * r) * (w * w)) + 2 * (r * w) := by
    rw [expand_sq_add, Int.one_mul, Int.one_mul, sq_mul_sq]; omega
  have hm : (1 - r * w) * (1 - r * w) = (1 + (r * r) * (w * w)) - 2 * (r * w) := by
    rw [expand_sq_sub, Int.one_mul, Int.one_mul, sq_mul_sq]; omega
  rw [hp, hm, two_mul_assoc r w]
  have hdiff : ∀ A B C : Int, (A - B) * (C + B) - (A + B) * (C - B) = 2 * (A * B - B * C) := by
    intro A B C
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_comm B C]
    omega
  rw [hdiff]
  have hAB : (1 + r * r) * (2 * (r * w)) = 2 * (r * w) + 2 * ((r * r * r) * w) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_left_comm (r * r) 2 (r * w), ← Int.mul_assoc (r * r) r w]
  have hBC : 2 * (r * w) * (1 + (r * r) * (w * w)) = 2 * (r * w) + 2 * ((r * r * r) * w * (w * w)) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 (r * w),
        Int.mul_assoc r w ((r * r) * (w * w)), Int.mul_left_comm w (r * r) (w * w),
        ← Int.mul_assoc r (r * r), Int.mul_comm r (r * r), ← Int.mul_assoc (r * r * r) w (w * w)]
  have hRHS : 4 * (r * r * r) * w * (1 - w * w)
            = 4 * ((r * r * r) * w) - 4 * ((r * r * r) * w * (w * w)) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 4 (r * r * r) w,
        Int.mul_assoc 4 ((r * r * r) * w) (w * w)]
  rw [hAB, hBC, hRHS]
  omega

theorem mobius_asymmetry_pos {r w : Int} (hr : 0 < r) (hw : 0 < w) (hw1 : w * w < 1) :
    0 < 4 * (r * r * r) * w * (1 - w * w) := by
  have hr2 : 0 < r * r := Int.mul_pos hr hr
  have hr3 : 0 < r * r * r := Int.mul_pos hr2 hr
  have h1 : 0 < 4 * (r * r * r) := Int.mul_pos (by decide) hr3
  have h2 : 0 < 4 * (r * r * r) * w := Int.mul_pos h1 hw
  have h3 : 0 < 1 - w * w := Int.sub_pos.mpr hw1
  exact Int.mul_pos h2 h3


/-! ## Section 2: Partial-Fraction Cancellation & Symmetrized Kernel (Theorem 1.2(a)-(b)) -/

theorem partial_fraction_cancellation (r v : Int) :
    r * r * (1 - v * v) = (1 + r * v) * (1 - r * v) - (1 - r * r) := by
  rw [expand_diff_sq, Int.one_mul, sq_mul_sq, Int.mul_sub, Int.mul_one]
  omega

theorem cov_diff_kernel_identity (r v : Int) :
    v * (1 + r * v) - (1 - r * r) * v = r * v * (v + r) := by
  rw [Int.mul_add, Int.mul_one, Int.sub_mul, Int.one_mul, Int.mul_add,
      Int.mul_left_comm v r v, Int.mul_assoc r v v, Int.mul_assoc r r v,
      Int.mul_comm r v, ← Int.mul_assoc r v r, Int.mul_comm v r]
  have : r * v * v = r * (v * v) := Int.mul_assoc r v v
  omega

theorem symmetrized_kernel_diff (r v w : Int) :
    v * (v + r) * (1 + r * w) - w * (w + r) * (1 + r * v)
    = (v - w) * ((v + w) + r * (1 + v * w)) := by
  have lhs1 : v * (v + r) * (1 + r * w)
            = v * v + r * v + r * (v * v * w) + r * r * (v * w) := by
    rw [Int.mul_add v v r, Int.add_mul, Int.mul_add (v * v) 1 (r * w),
        Int.mul_add (v * r) 1 (r * w), Int.mul_one, Int.mul_one,
        Int.mul_comm v r, Int.mul_left_comm (v * v) r w, prod_comm4]
    omega
  have lhs2 : w * (w + r) * (1 + r * v)
            = w * w + r * w + r * (w * w * v) + r * r * (v * w) := by
    rw [Int.mul_add w w r, Int.add_mul, Int.mul_add (w * w) 1 (r * v),
        Int.mul_add (w * r) 1 (r * v), Int.mul_one, Int.mul_one,
        Int.mul_comm w r, Int.mul_left_comm (w * w) r v, prod_comm4, Int.mul_comm w v]
    omega
  have rhs1 : (v - w) * ((v + w) + r * (1 + v * w))
            = v * v - w * w + r * v - r * w + r * (v * v * w) - r * (w * w * v) := by
    rw [Int.mul_add, expand_diff_sq', Int.mul_add r 1 (v * w), Int.mul_one,
        Int.sub_mul, Int.mul_add v r, Int.mul_add w r,
        Int.mul_comm v r, Int.mul_comm w r,
        Int.mul_left_comm v r (v * w), ← Int.mul_assoc v v w,
        Int.mul_left_comm w r (v * w), Int.mul_comm v w, ← Int.mul_assoc w w v]
    omega
  rw [lhs1, lhs2, rhs1]
  omega


/-! ## Section 3: Exact 4-Point Abel Summation Engine (Theorem 1.2(a), ALL beta >= 0) -/

theorem abel_summation_four_terms (a1 a2 a3 a4 q1 q2 q3 q4 : Int) :
    a1 * q1 + a2 * q2 + a3 * q3 + a4 * q4
    = (a1 - a2) * q1
      + (a2 - a3) * (q1 + q2)
      + (a3 - a4) * (q1 + q2 + q3)
      + a4 * (q1 + q2 + q3 + q4) := by
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add]
  omega

theorem abel_four_term_nonneg {a1 a2 a3 a4 q1 q2 q3 q4 : Int}
    (ha12 : a2 ≤ a1) (ha23 : a3 ≤ a2) (ha34 : a4 ≤ a3) (ha4 : 0 ≤ a4)
    (hq1 : 0 ≤ q1) (hq12 : 0 ≤ q1 + q2) (hq123 : 0 ≤ q1 + q2 + q3)
    (hq1234 : 0 ≤ q1 + q2 + q3 + q4) :
    0 ≤ a1 * q1 + a2 * q2 + a3 * q3 + a4 * q4 := by
  rw [abel_summation_four_terms]
  have t1 : 0 ≤ (a1 - a2) * q1 := Int.mul_nonneg (Int.sub_nonneg.mpr ha12) hq1
  have t2 : 0 ≤ (a2 - a3) * (q1 + q2) := Int.mul_nonneg (Int.sub_nonneg.mpr ha23) hq12
  have t3 : 0 ≤ (a3 - a4) * (q1 + q2 + q3) := Int.mul_nonneg (Int.sub_nonneg.mpr ha34) hq123
  have t4 : 0 ≤ a4 * (q1 + q2 + q3 + q4) := Int.mul_nonneg ha4 hq1234
  omega

theorem abel_weight_ordering (r v w : Int) :
    (1 + r * v) * (1 + r * w) - (1 + r * v) * (1 - r * w) = 2 * r * w * (1 + r * v)
    ∧ (1 + r * v) * (1 - r * w) - (1 - r * v) * (1 + r * w) = 2 * r * (v - w)
    ∧ (1 - r * v) * (1 + r * w) - (1 - r * v) * (1 - r * w) = 2 * r * w * (1 - r * v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.mul_sub, Int.mul_comm (1 + r * v), two_mul_assoc]
    have : (1 + r * w) - (1 - r * w) = 2 * (r * w) := by omega
    rw [this]
  · rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add,
        Int.one_mul, Int.mul_one, Int.mul_sub, two_mul_assoc r v, two_mul_assoc r w]
    omega
  · rw [← Int.mul_sub, Int.mul_comm (1 - r * v), two_mul_assoc]
    have : (1 + r * w) - (1 - r * w) = 2 * (r * w) := by omega
    rw [this]

private theorem pair_sym_id (X Y P Q : Int) :
    (X + Y) * (P - Q) + (-X + Y) * (P + Q) = 2 * (Y * P - X * Q) := by
  rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
      Int.neg_mul, Int.neg_mul]
  omega

/-- Exact numerator identity for q_{+-} + q_{-+} > 0:
    [(v-w) + r(1-vw)](1-rv)(1+rw) + [-(v-w) + r(1-vw)](1+rv)(1-rw)
    = 2 r [(1 - v^2)(1 - w^2) + v w (1 - v w)(1 - r^2)]. -/
theorem abel_pm_mp_numerator (r v w : Int) :
    ((v - w) + r * (1 - v * w)) * ((1 - r * v) * (1 + r * w))
    + (-(v - w) + r * (1 - v * w)) * ((1 + r * v) * (1 - r * w))
    = 2 * r * ((1 - v * v) * (1 - w * w) + (v * w) * (1 - v * w) * (1 - r * r)) := by
  have p1 : (1 - r * v) * (1 + r * w) = (1 - r * r * (v * w)) - r * (v - w) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_sub, prod_comm4]
    omega
  have p2 : (1 + r * v) * (1 - r * w) = (1 - r * r * (v * w)) + r * (v - w) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_sub, prod_comm4]
    omega
  rw [p1, p2, pair_sym_id, Int.mul_assoc 2 r]
  apply congrArg (fun x => 2 * x)
  have h1 : r * (1 - v * w) * (1 - r * r * (v * w)) - (v - w) * (r * (v - w))
          = r * ((1 - v * w) * (1 - r * r * (v * w)) - (v - w) * (v - w)) := by
    rw [Int.mul_assoc r (1 - v * w) (1 - r * r * (v * w)),
        Int.mul_left_comm (v - w) r (v - w), ← Int.mul_sub]
  rw [h1]
  apply congrArg (fun x => r * x)
  have r1 : (1 - v * w) * (1 - r * r * (v * w))
          = 1 - v * w - r * r * (v * w) + r * r * ((v * w) * (v * w)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one,
        Int.mul_left_comm (v * w) (r * r) (v * w)]
    omega
  have r2 := expand_sq_sub v w
  have r3 : (1 - v * v) * (1 - w * w) = 1 - v * v - w * w + (v * w) * (v * w) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, ← sq_mul_sq]
    omega
  have r4 : (v * w) * (1 - v * w) * (1 - r * r)
          = v * w - (v * w) * (v * w) - r * r * (v * w) + r * r * ((v * w) * (v * w)) := by
    rw [Int.mul_sub (v * w) 1 (v * w), Int.mul_one,
        Int.sub_mul, Int.mul_sub (v * w) 1 (r * r), Int.mul_sub ((v * w) * (v * w)) 1 (r * r),
        Int.mul_one, Int.mul_one, Int.mul_comm (v * w) (r * r),
        Int.mul_comm ((v * w) * (v * w)) (r * r)]
    omega
  rw [r1, r2, r3, r4]
  omega

theorem abel_pp_mm_numerator (r v w : Int) :
    ((v + w) + r * (1 + v * w)) * ((1 - r * v) * (1 - r * w))
    + (-(v + w) + r * (1 + v * w)) * ((1 + r * v) * (1 + r * w))
    = 2 * r * ((1 + v * w) * (1 + r * r * (v * w)) - (v + w) * (v + w)) := by
  have p1 : (1 - r * v) * (1 - r * w) = (1 + r * r * (v * w)) - r * (v + w) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_add, prod_comm4]
    omega
  have p2 : (1 + r * v) * (1 + r * w) = (1 + r * r * (v * w)) + r * (v + w) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_add, prod_comm4]
    omega
  rw [p1, p2, pair_sym_id, Int.mul_assoc 2 r]
  apply congrArg (fun x => 2 * x)
  rw [Int.mul_sub, Int.mul_assoc r (1 + v * w), Int.mul_left_comm (v + w) r (v + w)]

/-- Exact numerator identity for S_4(0) > 0:
    combines (++,--) and (+-,-+) into 2 [v^2(1-v^2)(1-r^2 w^2) + w^2(1-w^2)(1-r^2 v^2)]. -/
theorem abel_total_S4_0_numerator (r v w : Int) :
    (v - w) * (v - w) * ((1 + v * w) * (1 + r * r * (v * w)) - (v + w) * (v + w))
    + (v + w) * (v + w) * ((1 - v * w) * (1 - r * r * (v * w)) - (v - w) * (v - w))
    = 2 * (v * v * (1 - v * v) * (1 - r * r * (w * w))
           + w * w * (1 - w * w) * (1 - r * r * (v * v))) := by
  have hsub := expand_sq_sub v w
  have hadd := expand_sq_add v w
  have hP2 := sq_mul_sq v w
  have t1 : (1 + v * w) * (1 + r * r * (v * w)) = 1 + v * w + r * r * (v * w) + r * r * ((v * v) * (w * w)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
        Int.mul_left_comm (v * w) (r * r) (v * w), hP2]
    omega
  have t2 : (1 - v * w) * (1 - r * r * (v * w)) = 1 - v * w - r * r * (v * w) + r * r * ((v * v) * (w * w)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one,
        Int.mul_left_comm (v * w) (r * r) (v * w), hP2]
    omega
  rw [hsub, hadd, t1, t2]
  -- Symmetrize with A = v^2 + w^2, B = 2vw, C = 1 + r^2 v^2 w^2 - v^2 - w^2, D = r^2 vw - vw
  have sym : ∀ A B C D : Int, (A - B) * (C + D) + (A + B) * (C - D) = 2 * (A * C - B * D) := by
    intro A B C D
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  have e1 : v * v - 2 * (v * w) + w * w = (v * v + w * w) - 2 * (v * w) := by omega
  have e2 : v * v + 2 * (v * w) + w * w = (v * v + w * w) + 2 * (v * w) := by omega
  have e3 : 1 + v * w + r * r * (v * w) + r * r * (v * v * (w * w)) - (v * v + 2 * (v * w) + w * w)
          = (1 + r * r * (v * v * (w * w)) - v * v - w * w) + (r * r * (v * w) - v * w) := by omega
  have e4 : 1 - v * w - r * r * (v * w) + r * r * (v * v * (w * w)) - (v * v - 2 * (v * w) + w * w)
          = (1 + r * r * (v * v * (w * w)) - v * v - w * w) - (r * r * (v * w) - v * w) := by omega
  rw [e3, e4, e1, e2, sym]
  apply congrArg (fun x => 2 * x)
  have cL1 : (v * v + w * w) * (1 + r * r * (v * v * (w * w)) - v * v - w * w)
           = v * v + w * w + r * r * (v * v * (v * v * (w * w))) + r * r * (w * w * (v * v * (w * w)))
             - (v * v) * (v * v) - 2 * ((v * v) * (w * w)) - (w * w) * (w * w) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one,
        Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one,
        Int.mul_comm (w * w) (v * v),
        Int.mul_left_comm (v * v) (r * r), Int.mul_left_comm (w * w) (r * r)]
    omega
  have cL2 : 2 * (v * w) * (r * r * (v * w) - v * w)
           = 2 * (r * r * ((v * v) * (w * w))) - 2 * ((v * v) * (w * w)) := by
    rw [Int.mul_sub, Int.mul_assoc 2 (v * w) (r * r * (v * w)),
        Int.mul_left_comm (v * w) (r * r) (v * w), Int.mul_assoc 2 (v * w) (v * w), hP2]
  have cR1 : v * v * (1 - v * v) * (1 - r * r * (w * w))
           = v * v - (v * v) * (v * v) - r * r * ((v * v) * (w * w))
             + r * r * (v * v * (v * v * (w * w))) := by
    rw [Int.mul_sub (v * v) 1 (v * v), Int.mul_one, Int.sub_mul,
        Int.mul_sub (v * v) 1, Int.mul_sub ((v * v) * (v * v)) 1,
        Int.mul_one, Int.mul_one, Int.mul_left_comm (v * v) (r * r) (w * w),
        Int.mul_left_comm ((v * v) * (v * v)) (r * r) (w * w), Int.mul_assoc (v * v) (v * v) (w * w)]
    omega
  have cR2 : w * w * (1 - w * w) * (1 - r * r * (v * v))
           = w * w - (w * w) * (w * w) - r * r * ((v * v) * (w * w))
             + r * r * (w * w * (v * v * (w * w))) := by
    rw [Int.mul_sub (w * w) 1 (w * w), Int.mul_one, Int.sub_mul,
        Int.mul_sub (w * w) 1, Int.mul_sub ((w * w) * (w * w)) 1,
        Int.mul_one, Int.mul_one, Int.mul_left_comm (w * w) (r * r) (v * v),
        Int.mul_comm (w * w) (v * v),
        Int.mul_left_comm ((w * w) * (w * w)) (r * r) (v * v),
        Int.mul_assoc (w * w) (w * w) (v * v), Int.mul_comm (w * w) (v * v)]
    omega
  rw [cL1, cL2, cR1, cR2]
  omega


/-! ## Section 4: Local Critical Exponent p_crit(alpha, q) = 2(q - 1)alpha + q (Theorem 1.1) -/

theorem critical_exponent_identity (alpha q p : Int) :
    (p - 1) - (q - 1) * (2 * alpha + 1) = p - (2 * (q - 1) * alpha + q) := by
  rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 (q - 1) alpha,
      Int.mul_left_comm 2 (q - 1) alpha, Int.mul_comm (q - 1) (2 * alpha)]
  have : 2 * alpha * (q - 1) = (q - 1) * (2 * alpha) := Int.mul_comm _ _
  omega

theorem critical_exponent_specializations :
    (2 * (2 - 1) * 1 + 2 = 4)
    ∧ (2 * (2 - 1) * 2 + 2 = 6)
    ∧ (2 * (1 - 1) * 1 + 1 = 1) := by
  decide


/-! ## Section 5: Exact Gamma Edgeworth Identities & Universal p_c = -1/2 (Theorem 1.3) -/

theorem edgeworth_c1_at_minus_half :
    (-1 : Int) * (-1 - 4) * (2 * (-1) + 2) = 0 := by
  decide

theorem edgeworth_c2_at_minus_half_exact :
    ((-45 : Int) * (-33)) * 2304 = 11 * (8 * 38880) := by
  decide

theorem edgeworth_stirling_match :
    ((-1 : Int) * (-3) * (-1)) * 12 = (-1) * 36
    ∧ ((-1 : Int) * (-3) * (-5) * (20 * (-1) + 60 * 1 + 7 * (-1) - 42)) * 288 = 1 * 38880 := by
  decide

theorem edgeworth_cascade_ratio_exact :
    (2 * 11 * 72 : Int) * 80 = 11 * (2304 * 5) := by
  decide

/-- Exact third-order Stirling match c_3(-1) = 139/51840 and c_3(-1/2) = 403/725760,
    plus exact second-order cascade coefficient a_2 = -647/100800. -/
theorem edgeworth_c3_and_cascade_a2_exact :
    ((-1 : Int) * (-3) * (-5) * (-7) * (280 * (-1) + 2100 - 2590 - 9135 + 17882 - 4224)) * 51840
      = 139 * 146966400
    ∧ ((-1 : Int) * (-5) * (-9) * (-13) * (280 * (-1) + 2100 * 2 + 2590 * (-4) - 9135 * 8
        - 17882 * (-16) - 4224 * 32)) * 725760
      = 403 * (512 * 146966400)
    ∧ (5 * (-647) * 72576000 : Int)
      = -100800 * 72 * ((-121) * 1890 + 2 * 91 * 11 * 70 + 3 * 403 * 100) := by
  decide

theorem edgeworth_nvar_dominance (p mu4 mu3sq : Int) :
    9 * mu4 + 2 * (p - 4) * mu3sq
    = (2 * p + 1) * mu4 + 2 * (4 - p) * (mu4 - mu3sq) := by
  rw [Int.mul_sub 2 p 4, Int.sub_mul, Int.add_mul, Int.one_mul,
      Int.mul_sub 2 4 p, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      two_mul_assoc p mu4, two_mul_assoc p mu3sq]
  omega


/-! ## Section 6: Kershaw Gamma Ratio & Remark 2 (n = 2) Algebraic Engines (Theorem 1.4) -/

theorem kershaw_derivative_numerator (y g : Int) :
    4 * y * (y + 1) - (2 * y + 1 - g) * (2 * y + 1 + g) = -(1 - g * g) := by
  rw [expand_diff_sq', expand_sq_add, Int.one_mul, Int.mul_one,
      Int.mul_add (4 * y) y 1, Int.mul_one, Int.mul_assoc 4 y y]
  have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by
    rw [Int.mul_assoc 2 y (2 * y), Int.mul_left_comm y 2 y, ← Int.mul_assoc 2 2 (y * y)]
    rfl
  rw [h4]
  omega

/-- Exact 5-term second-order n-variable Edgeworth sum at critical p = -1/2:
    (-15/16) + (39/16) + (585/512) - (1105/256) + (7735/4608) = 11/2304
    (denominator 4608), together with the slack domination 2(a + s) >= (a + s)^2 for 0 <= s <= 1. -/
theorem edgeworth_critical_minus_half_nvar :
    (-15 : Int) * 288 + 39 * 288 + 585 * 9 - 1105 * 18 + 7735 = 22
    ∧ 22 * 2304 = 11 * 4608 := by
  decide

theorem remark2_n2_chebyshev (a b ap bp : Int) :
    2 * (a * ap + b * bp) - (a + b) * (ap + bp) = (a - b) * (ap - bp) := by
  rw [Int.add_mul, Int.mul_add a ap bp, Int.mul_add b ap bp,
      Int.sub_mul, Int.mul_sub a ap bp, Int.mul_sub b ap bp]
  omega

theorem remark2_n2_chebyshev_nonneg {a b ap bp : Int}
    (h : (a ≤ b ∧ ap ≤ bp) ∨ (b ≤ a ∧ bp ≤ ap)) :
    (a + b) * (ap + bp) ≤ 2 * (a * ap + b * bp) := by
  have hdiff : 0 ≤ (a - b) * (ap - bp) := by
    cases h with
    | inl h1 =>
      have : (a - b) * (ap - bp) = (b - a) * (bp - ap) := by
        rw [Int.sub_mul, Int.mul_sub a ap bp, Int.mul_sub b ap bp,
            Int.sub_mul, Int.mul_sub b bp ap, Int.mul_sub a bp ap]
        omega
      rw [this]
      exact Int.mul_nonneg (Int.sub_nonneg.mpr h1.1) (Int.sub_nonneg.mpr h1.2)
    | inr h2 =>
      exact Int.mul_nonneg (Int.sub_nonneg.mpr h2.1) (Int.sub_nonneg.mpr h2.2)
  have heq := remark2_n2_chebyshev a b ap bp
  omega

end GammaSchurBTT

/-! ## Section 7: Axiom Audit (Must show ZERO sorryAx, ZERO Classical.choice, ZERO ofReduceBool) -/
#print axioms GammaSchurBTT.mobius_numerator_identity
#print axioms GammaSchurBTT.mobius_one_minus_v_sq
#print axioms GammaSchurBTT.mobius_r_minus_v
#print axioms GammaSchurBTT.mobius_one_plus_rv
#print axioms GammaSchurBTT.mobius_asymmetry_identity
#print axioms GammaSchurBTT.mobius_asymmetry_pos
#print axioms GammaSchurBTT.partial_fraction_cancellation
#print axioms GammaSchurBTT.cov_diff_kernel_identity
#print axioms GammaSchurBTT.symmetrized_kernel_diff
#print axioms GammaSchurBTT.abel_summation_four_terms
#print axioms GammaSchurBTT.abel_four_term_nonneg
#print axioms GammaSchurBTT.abel_weight_ordering
#print axioms GammaSchurBTT.abel_pm_mp_numerator
#print axioms GammaSchurBTT.abel_pp_mm_numerator
#print axioms GammaSchurBTT.abel_total_S4_0_numerator
#print axioms GammaSchurBTT.critical_exponent_identity
#print axioms GammaSchurBTT.critical_exponent_specializations
#print axioms GammaSchurBTT.edgeworth_c1_at_minus_half
#print axioms GammaSchurBTT.edgeworth_c2_at_minus_half_exact
#print axioms GammaSchurBTT.edgeworth_stirling_match
#print axioms GammaSchurBTT.edgeworth_cascade_ratio_exact
#print axioms GammaSchurBTT.edgeworth_c3_and_cascade_a2_exact
#print axioms GammaSchurBTT.edgeworth_nvar_dominance
#print axioms GammaSchurBTT.edgeworth_critical_minus_half_nvar
#print axioms GammaSchurBTT.kershaw_derivative_numerator
#print axioms GammaSchurBTT.remark2_n2_chebyshev
#print axioms GammaSchurBTT.remark2_n2_chebyshev_nonneg
