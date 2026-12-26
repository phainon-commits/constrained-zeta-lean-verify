import Analysis.UpperLaw

set_option autoImplicit false
open ConstrainedZeta.Hidden.Endpoint Real Filter Topology

example : cap 1 = exp (-1) := by simp [cap]
example : cap (-2) = cap 0 := by norm_num [cap]
example : cap 2 = 2 * exp (-2) := by norm_num [cap]
example : cap 2 < cap 1 := by
  norm_num [cap]
  rw [show (-2:ℝ) = -1 + -1 by norm_num, exp_add, ← mul_assoc]
  exact (mul_lt_of_lt_one_left (exp_pos _) (by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    have h := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)
    linarith))
example : ¬ (1 < ((1:NNReal):ℝ)) := by simp
example : ∀ ε : ℝ, 0 < ε → ∀ᶠ (k : ℕ) in atTop,
    (k:ℝ)*√(delta 1 2 k) ≤ profile 1 0 (1/2*log 4) k + ε := by
  simpa [show (2:ℝ) - 1 = 1 by norm_num] using (A1_upper (d:=1) (L:=2) (by decide) (by norm_num)).1
example : ∀ ε : ℝ, 0 < ε → ∀ᶠ (r : ℕ) in atTop,
    (2*r+1:ℝ)*√(width 1 1 r) ≤ profile 1 1 (1/2*log (4/exp 1)) (2*r+1) + ε := by
  simpa using (A2_upper (d:=1) (L:=1) (by decide) (by simp) (by simp)).2
example : ∀ ε : ℝ, 0 < ε → ∀ᶠ (k : ℕ) in atTop,
    (k:ℝ)*√(delta 1 1 k) ≤ profile 1 1 (1/2*log (4/exp 1)) k + ε := by
  have hw : Tendsto (fun k : ℕ => ((1:ℕ):ℝ)*log (k:ℝ)*(((1:NNReal):ℝ)-1)) atTop (𝓝 0) := by
    simp
  simpa [exp_neg, div_eq_mul_inv] using
    (A3_upper (d:=1) (M:=fun _ => 1) (β:=0) (by decide) hw).1
