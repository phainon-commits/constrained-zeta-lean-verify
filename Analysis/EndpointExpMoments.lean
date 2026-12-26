import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Volume II A §2.1. Exponential moments on the unit interval.
Integration by parts leaves an exponentially small boundary term. -/

set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Filter Topology
noncomputable section

def expMoment (d : ℕ) (u : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, y ^ d * Real.exp (-(u * y))

theorem expMoment_nonneg (d : ℕ) (u : ℝ) : 0 ≤ expMoment d u := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (Real.exp_pos _).le

private theorem expMoment_parts (d : ℕ) (u : ℝ) :
    u * expMoment d u =
      (0:ℝ)^d + d * expMoment (d-1) u - Real.exp (-u) := by
  have hp (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ => y ^ d) ((d : ℝ) * x ^ (d - 1)) x := hasDerivAt_pow d x
  have he (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ => Real.exp (-(u*y))) (Real.exp (-(u*x)) * (-u)) x := by
    simpa using (((hasDerivAt_id' x).const_mul u).neg.exp)
  have hi : IntervalIntegrable (fun x : ℝ => (d : ℝ) * x ^ (d-1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun x : ℝ => Real.exp (-(u*x)) * (-u)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp he hi hj
  simp only [one_pow, one_mul, mul_one, mul_zero, neg_zero, Real.exp_zero] at h
  simp_rw [← mul_assoc, intervalIntegral.integral_mul_const] at h
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at h
  unfold expMoment
  linarith

theorem expMoment_zero (u : ℝ) :
    u * expMoment 0 u = 1 - Real.exp (-u) := by
  simpa using expMoment_parts 0 u

theorem expMoment_succ (d : ℕ) (u : ℝ) :
    u * expMoment (d+1) u = ((d:ℝ)+1) * expMoment d u - Real.exp (-u) := by
  simpa using expMoment_parts (d+1) u

private theorem expMoment_scaled_succ (d : ℕ) (u : ℝ) :
    u^(d+1+1) * expMoment (d+1) u =
      ((d:ℝ)+1) * (u^(d+1) * expMoment d u) - u^(d+1) * Real.exp (-u) := by
  rw [pow_succ u (d+1), mul_assoc, expMoment_succ]
  ring

theorem expMoment_le (d : ℕ) {u : ℝ} (hu : 0 < u) :
    u^(d+1) * expMoment d u ≤ (d.factorial:ℝ) := by
  induction d with
  | zero =>
    rw [pow_one, expMoment_zero, Nat.factorial_zero, Nat.cast_one]
    exact sub_le_self _ (Real.exp_pos _).le
  | succ d ih =>
    rw [expMoment_scaled_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem tendsto_expMoment (d : ℕ) :
    Tendsto (fun u : ℝ => u^(d+1) * expMoment d u) atTop (𝓝 (d.factorial:ℝ)) := by
  induction d with
  | zero =>
    simpa only [zero_add, pow_one, expMoment_zero, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
  | succ d ih =>
    simp_rw [expMoment_scaled_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simpa only [sub_zero] using (ih.const_mul ((d:ℝ)+1)).sub
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d+1))

theorem tendsto_expMoment_corrected (d : ℕ) :
    Tendsto (fun u : ℝ => u^(d+1) * (expMoment d u - u * expMoment (d+2) u))
      atTop (𝓝 (d.factorial:ℝ)) := by
  have h := (tendsto_expMoment d).sub ((tendsto_expMoment (d+2)).mul
    (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [pow_succ u (d+2), pow_succ u (d+1)]
  field_simp

end
end ConstrainedZeta.Hidden.Endpoint
