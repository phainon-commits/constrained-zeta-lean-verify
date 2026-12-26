import Analysis.LowerExact

set_option autoImplicit false
open ConstrainedZeta.Hidden.Endpoint Real Filter Topology MeasureTheory Set

example : (nodePoly 3).eval 1 = 0 := by simpa using (node_angle (k:=3) (by decide) 0).1
example : |(Polynomial.derivative (nodePoly 3)).eval 1| = 6 := by
  simpa [show (2:ℝ) * 3 = 6 by norm_num] using (node_angle (k:=3) (by decide) 0).2
example : |(Polynomial.derivative (nodePoly 2)).eval 0| = 2 := by
  simpa using (node_angle (k:=2) (by decide) 1).2
example : ¬ |(Polynomial.derivative (nodePoly 2)).eval 0| = 4 := by
  have he := (node_angle (k:=2) (by decide) 1).2
  norm_num at he
  linarith
example : (rhoLaw 2 1 (1/2)).real (Iic (1/4)) = 1/16 := by
  rw [rhoLaw_Iic (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
example : (rhoLaw 3 1 (1/2)).real (Iic (-1)) = 0 := rhoLaw_Iic_left _ _ _ (by norm_num)
example : (∫ x, x^2 ∂(rhoLaw 2 1 (1/4) + minusLaw 3 2 1 (1/4) 1)) =
    ∫ x, x^2 ∂plusLaw 3 2 1 (1/4) 1 :=
  lowerLaw_moments (by decide) (by norm_num) (by norm_num) (by norm_num) _ _ (by decide)
example : (fillLaw 2 1 (1/4) (1/2) 1 0).real univ = 3/4 := by
  rw [fillLaw_mass _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [fillMass]
example : (fillLaw 3 1 (1/2) (1/2) (1/2) 1).real univ = 0 := by
  rw [fillLaw_mass _ (by norm_num) le_rfl le_rfl (by norm_num)]
  norm_num [fillMass]
example : lowerB 4 2 = 1/2 := by norm_num [lowerB]
example : lowerB 4 (1/2) = 3/4 := by norm_num [lowerB]
example : ∀ᶠ k : ℕ in atTop, lowerGap (profile 1 0 (1/2*log 4 - 1)) k ∈ gaps 1 2 k := by
  simpa [show (2:ℝ)-1=1 by norm_num] using
    A1_lower (d:=1) (L:=2) (by decide) (by norm_num) 1 zero_lt_one
example : Tendsto (fun k : ℕ => (k:ℝ)*√(delta 1 2 k) - profile 1 0 (1/2*log 4) k)
    atTop (𝓝 0) := by
  simpa [show (2:ℝ)-1=1 by norm_num] using (A1 (d:=1) (L:=2) (by decide) (by norm_num)).1
example : Tendsto (fun r : ℕ => (2*r+1:ℝ)*√(width 1 1 r) -
    profile 1 1 (1/2*log (4/exp 1)) (2*r+1)) atTop (𝓝 0) := by
  simpa using (A2 (d:=1) (L:=1) (by decide) (by simp) (by simp)).2
example : Tendsto (fun k : ℕ => (k:ℝ)*√(delta 1 1 k) - profile 1 1 (1/2*log (4/exp 1)) k)
    atTop (𝓝 0) := by
  simpa [exp_neg, div_eq_mul_inv] using
    (A3 (d:=1) (M:=fun _ => 1) (β:=0) (by decide) (by simp)).1
