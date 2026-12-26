import Analysis.EndpointLayer

/-! Volume II A §4, power-law model and inversion of the variance bound. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory
open scoped Interval Real

private theorem integral_power_from_zero {d u : ℝ} (hd : 0 < d) :
    (∫ t in (0 : ℝ)..u, t ^ d) = u ^ (d + 1) / (d + 1) := by
  rw [integral_rpow (Or.inl (show -1 < d by linarith)),
    Real.zero_rpow (show d + 1 ≠ 0 by positivity), sub_zero]

/-- The second-moment integral for a real power-law exponent. -/
theorem power_two {c d L u : ℝ} (hd : 0 < d) (hL : 0 < L) (hu : 0 ≤ u) :
    (2 : ℝ) * (∫ t in (0 : ℝ)..u, (u - t) * (c * (t / L) ^ d)) =
      2 * c * u ^ (d + 2) / ((d + 1) * (d + 2) * L ^ d) := by
  let A := c / L ^ d
  have hsplit :
      (∫ t in (0 : ℝ)..u, (u - t) * (c * (t / L) ^ d)) =
        ∫ t in (0 : ℝ)..u, (u * A) * t ^ d - A * t ^ (d + 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu] at ht
    change (u - t) * (c * (t / L) ^ d) = (u * A) * t ^ d - A * t ^ (d + 1)
    rw [Real.div_rpow ht.1 hL.le,
      Real.rpow_add_of_nonneg ht.1 hd.le (show (0 : ℝ) ≤ 1 by norm_num),
      Real.rpow_one]
    dsimp [A]
    ring
  have hd1 : 0 < d + 1 := by positivity
  have hfirst : IntervalIntegrable (fun t : ℝ => (u * A) * t ^ d) volume 0 u :=
    (continuous_const.mul (Real.continuous_rpow_const hd.le)).intervalIntegrable 0 u
  have hsecond : IntervalIntegrable (fun t : ℝ => A * t ^ (d + 1)) volume 0 u :=
    (continuous_const.mul (Real.continuous_rpow_const hd1.le)).intervalIntegrable 0 u
  have hd2 : 0 < d + 2 := by positivity
  have hLpow : 0 < L ^ d := Real.rpow_pos_of_pos hL d
  have hplus : u ^ (d + 2) = u ^ (d + 1) * u := by
    rw [show d + 2 = d + 1 + 1 by ring,
      Real.rpow_add_of_nonneg hu hd1.le (show (0 : ℝ) ≤ 1 by norm_num), Real.rpow_one]
  rw [hsplit, intervalIntegral.integral_sub hfirst hsecond,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_power_from_zero hd, integral_power_from_zero hd1,
    show d + 1 + 1 = d + 2 by ring, hplus]
  dsimp [A]
  field_simp [hd1.ne', hd2.ne', hLpow.ne']
  ring

/-- Taking the positive (d+2)-th root of the variance inequality. -/
theorem variance_root {c d L u v : ℝ} (hc : 0 < c) (hd : 0 < d) (hL : 0 < L)
    (hu : 0 ≤ u)
    (hv : 2 * c * u ^ (d + 2) / ((d + 1) * (d + 2) * L ^ d) ≤ v) :
    u ≤ ((d + 1) * (d + 2) * L ^ d * v / (2 * c)) ^ (1 / (d + 2)) := by
  have hd2 : 0 < d + 2 := by positivity
  have hscale : 0 < (d + 1) * (d + 2) * L ^ d := by positivity
  have hc2 : 0 < 2 * c := by positivity
  have hpower : u ^ (d + 2) ≤ (d + 1) * (d + 2) * L ^ d * v / (2 * c) := by
    apply (le_div_iff₀ hc2).mpr
    simpa only [mul_comm (u ^ (d + 2)), mul_comm v] using (div_le_iff₀ hscale).mp hv
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hpower
    (show 0 ≤ (1 / (d + 2) : ℝ) by positivity)
  rw [← Real.rpow_mul hu, show (d + 2) * (1 / (d + 2)) = 1 by field_simp [hd2.ne'],
    Real.rpow_one] at hroot
  exact hroot

end ConstrainedZeta.Hidden.Endpoint
