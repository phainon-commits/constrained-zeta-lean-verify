import Analysis.EndpointGeometry

/-! Pointwise bounds for the endpoint integral, including a uniform correction
term on the whole rescaled interval. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real
noncomputable section

variable {a y r B δ : ℝ}

theorem phase_uniform (hr : 0 ≤ r) (ha : r ≤ a) (ha' : a ≤ 1/2) :
    0 ≤ phase r ∧ 2*r - 2*a^2 ≤ phase r ∧ phase r ≤ 2*r + 4*a^2 := by
  have hu : r < 1 := by linarith
  obtain ⟨h₁,h₂⟩ := phase_bound hr hu
  have hsq : r^2 ≤ a^2 := by nlinarith
  refine ⟨le_trans (by positivity) h₁, le_trans ?_ h₁, le_trans h₂ ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) hr]
  · rw [div_le_iff₀ (sub_pos.mpr hu)]
    nlinarith [mul_le_mul_of_nonneg_left (ha.trans ha') (sq_nonneg a)]

theorem scaled_phase (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 0 ≤ r) (he : r^2*(1-a^2*y) = a^2*(1-y)) :
    0 ≤ phase r ∧ 2*a - a*y - 2*a^2 - a*y^2 ≤ phase r ∧
      phase r ≤ 2*a - a*y + 6*a^2 := by
  obtain ⟨h,hl,hu⟩ := scaled_bounds ha (by linarith) hy hy' hr he
  obtain ⟨h₀,h₁,h₂⟩ := phase_uniform hr h ha'
  exact ⟨h₀,by linarith,by linarith⟩

theorem scaled_phase_arg (hδ : 0 ≤ δ) (hB : δ < B) (hy' : y ≤ 1) :
    (√((δ-δ*y)/(B-δ*y)))^2 * (1-(√(δ/B))^2*y) = (√(δ/B))^2*(1-y) := by
  have hv : δ*y ≤ δ := mul_le_of_le_one_right hδ hy'
  have hx := sub_pos.mpr (hv.trans_lt hB)
  have hp := hδ.trans_lt hB
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr hv) hx.le), sq_sqrt (div_nonneg hδ hp.le)]
  field_simp

theorem envelope (n : ℕ) (hδ : 0 ≤ δ) (hB : δ < B) (ha : a = √(δ/B)) (ha' : a ≤ 1/2)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    exp (-(2*n*a^2)) * exp (-(n*a*y)) * (1 - n*a*y^2) ≤
      4 * endpoint n δ B (δ*y) * exp (-(2*n*a)) ∧
    4 * endpoint n δ B (δ*y) * exp (-(2*n*a)) ≤
      exp (6*n*a^2) * exp (-(n*a*y)) + 3 * exp (-(2*n*a)) := by
  have harg := scaled_phase_arg hδ hB hy'
  rw [← ha] at harg
  obtain ⟨h₀,h₁,h₂⟩ := scaled_phase (ha.symm ▸ sqrt_nonneg _) ha' hy hy'
    (sqrt_nonneg _) harg
  let t := phase (√((δ-δ*y)/(B-δ*y)))
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hlow : -(2*n*a^2) + -(n*a*y) + -(n*a*y^2) ≤ n*t + -(2*n*a) := by
    unfold t
    linarith [mul_le_mul_of_nonneg_left h₁ hn]
  have hupp : n*t + -(2*n*a) ≤ 6*n*a^2 + -(n*a*y) := by
    unfold t
    linarith [mul_le_mul_of_nonneg_left h₂ hn]
  have hm : exp (-(n*t)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn h₀))
  rw [endpoint_exp n (mul_le_of_le_one_right hδ hy') hB]
  constructor
  · calc
      _ ≤ exp (-(2*n*a^2)) * exp (-(n*a*y)) * exp (-(n*a*y^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [add_one_le_exp (-(n*a*y^2))]
      _ ≤ exp (n*t) * exp (-(2*n*a)) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr hlow
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        change exp (n*t) ≤ 2 + exp (n*t) + exp (-(n*t))
        linarith [exp_pos (-(n*t))]
  · calc
      _ ≤ (exp (n*t) + 3) * exp (-(2*n*a)) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        change 2 + exp (n*t) + exp (-(n*t)) ≤ exp (n*t) + 3
        linarith
      _ ≤ _ := by
        rw [add_mul, ← exp_add, ← exp_add]
        exact add_le_add_left (exp_le_exp.mpr hupp) _

end
end ConstrainedZeta.Hidden.Endpoint
