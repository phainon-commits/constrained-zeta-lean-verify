import Analysis.EndpointPhase

/-! Uniform bounds for the scaled endpoint argument, y = x/δ and a² = δ/B. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real
noncomputable section
variable {a y r : ℝ}

theorem sqrt_quadratic_lower (hy : 0 ≤ y) (hy' : y ≤ 1) :
    1 - y/2 - y^2/2 ≤ √(1-y) := by
  have he : 1-y - (1-y/2-y^2/2)^2 = y^2*(1-y)*(3+y)/4 := by ring
  have hy0 := sub_nonneg.mpr hy'
  have h3 : 0 ≤ 3 + y := add_nonneg (by norm_num) hy
  nlinarith [sq_sqrt hy0, sqrt_nonneg (1-y),
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg y) hy0) h3) (by norm_num : (0:ℝ) ≤ 4)]

theorem sqrt_linear_upper (hy' : y ≤ 1) : √(1-y) ≤ 1-y/2 := by
  nlinarith [sq_sqrt (sub_nonneg.mpr hy'),sq_nonneg y]

theorem scaled_bounds (ha : 0 ≤ a) (ha' : a < 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 0 ≤ r) (he : r^2*(1-a^2*y) = a^2*(1-y)) :
    r ≤ a ∧ a*(1-y/2-y^2/2) ≤ r ∧ r ≤ a*(1-y/2)+a^2 := by
  have ht : 0 ≤ 1-a^2 := by nlinarith
  have hp : 0 < 1-a^2*y := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hy')]
  have hr' : r ≤ a := by
    have : r^2 ≤ a^2 := by
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [he]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ht hy]) (sq_nonneg a)
    nlinarith
  have hs := sq_sqrt (sub_nonneg.mpr hy')
  have hl : a*√(1-y) ≤ r := by
    have : (a*√(1-y))^2 ≤ r^2 := by
      rw [mul_pow, hs, ← he]
      exact mul_le_of_le_one_right (sq_nonneg r) (sub_le_self _ (by positivity))
    nlinarith
  have hu : r*(1-a^2*y) ≤ a*√(1-y) := by
    have : (r*(1-a^2*y))^2 ≤ (a*√(1-y))^2 := by
      rw [mul_pow, mul_pow, hs, ← he]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
      rw [sq]
      exact mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity))
    nlinarith [show 0 ≤ a*√(1-y) by positivity]
  refine ⟨hr', (mul_le_mul_of_nonneg_left (sqrt_quadratic_lower hy hy') ha).trans hl, ?_⟩
  have hl' := hu.trans (mul_le_mul_of_nonneg_left (sqrt_linear_upper hy') ha)
  have hprod : r*y ≤ 1 := mul_le_one₀ (hr'.trans ha'.le) hy hy'
  nlinarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg a)]

end
end ConstrainedZeta.Hidden.Endpoint
