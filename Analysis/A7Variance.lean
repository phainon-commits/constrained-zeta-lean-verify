import Analysis.A7Power
import Analysis.A7Layer
import Analysis.A7Packing
import Analysis.A7Moments

/-! Volume II A7. Sharp two-moment necessary conditions under lower ball mass. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
  {L : NNReal} {c d a u : ℝ}

theorem BallMass.variance_test (h : BallMass μ c d) (hd : 0 < d)
    (hL : 1 ≤ (L:ℝ)) (hl : LipschitzWith L f) (hf : UnitLaw μ f)
    {x : X} (hx : f x ≤ a) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    2*c*u^(d+2)/((d+1)*(d+2)*(L:ℝ)^d) ≤
      variance μ f + ((∫ y, f y ∂μ) - a - u)^2 := by
  have hlp : 0 < (L:ℝ) := zero_lt_one.trans_le hL
  let g (y : X) := (L:ℝ) * dist y x
  have hm : Measurable g := (show Continuous g by unfold g; fun_prop).measurable
  have hn : ∀ᵐ y ∂μ, 0 ≤ g y := Filter.Eventually.of_forall fun _ =>
    mul_nonneg hlp.le dist_nonneg
  have ht (t : ℝ) (ht : t ∈ Set.Icc 0 u) : c * (t / (L:ℝ))^d ≤ μ.real {y | g y ≤ t} := by
    rcases ht.1.eq_or_lt with he|hp
    · rw [← he, zero_div, Real.zero_rpow hd.ne', mul_zero]
      exact measureReal_nonneg
    refine (h x _ (div_pos hp hlp) ((div_le_one hlp).mpr (ht.2.trans (hu1.trans hL)))).trans
      (measureReal_mono ?_)
    intro y hy
    change (L:ℝ) * dist y x ≤ t
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ hlp).mp (Metric.mem_ball.mp hy)).le
  have hi : IntervalIntegrable (fun t => (u-t) * (c * (t / (L:ℝ))^d)) volume 0 u := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul
      ((continuous_id.div_const _).rpow_const (fun _ => Or.inr hd.le)))
  have hc : (∫ y, kernel 2 u (g y) ∂μ) ≤ ∫ y, (f y - (a+u))^2 ∂μ := by
    apply integral_mono (integrable_kernel μ hm hn hu _) (hf.integrable_shift_sq _)
    intro y
    change kernel 2 u (g y) ≤ (f y - (a+u))^2
    unfold kernel
    split
    · next hgy =>
        have hm' := hl.dist_le_mul y x
        rw [Real.dist_eq] at hm'
        have hy : f y - f x ≤ g y := (le_abs_self _).trans hm'
        rw [sq_le_sq, abs_of_nonneg (sub_nonneg.mpr hgy)]
        exact le_trans (by linarith : u - g y ≤ -(f y - (a + u))) (neg_le_abs _)
    · exact sq_nonneg _
  rw [kernel_two_exact μ hm hn hu, hf.center, ← sub_sub] at hc
  rw [← power_two hd hlp hu]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hc
  exact intervalIntegral.integral_mono_on hu hi (intervalIntegrable_cdf_weight μ hm hu)
    fun t ht' => mul_le_mul_of_nonneg_left (ht t ht') (sub_nonneg.mpr ht'.2)

/-- A pointwise lower bound, so taking the minimum requires no further loss. -/
theorem BallMass.A7 (h : BallMass μ c d) (hc : 0 < c) (hd : 0 < d)
    (hL : 1 ≤ (L:ℝ)) (hl : LipschitzWith L f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (x : X) :
    (∫ y, f y ∂μ) - ((d+1)*(d+2)*(L:ℝ)^d*variance μ f/(2*c))^(1/(d+2)) ≤ f x := by
  have hf : UnitLaw μ f := ⟨hl.continuous.aestronglyMeasurable, Filter.Eventually.of_forall hb⟩
  let m := ∫ y, f y ∂μ
  have hi : Integrable f μ := by simpa using hf.integrable_pow 1
  have hm : m ≤ 1 := by
    simpa [m] using integral_mono hi (integrable_const (1:ℝ)) (fun y => (hb y).2)
  have hp : 0 < (L:ℝ) := zero_lt_one.trans_le hL
  rw [sub_le_comm]
  by_cases hu : 0 ≤ m - f x
  · have hu1 : m - f x ≤ 1 := (sub_le_self _ (hb x).1).trans hm
    apply variance_root hc hd hp hu
    simpa [m] using h.variance_test hd hL hl hf (le_refl (f x)) hu hu1
  · have hv : 0 ≤ variance μ f := by
      have ht := hf.center (∫ y, f y ∂μ)
      rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at ht
      exact ht ▸ integral_nonneg fun _ => sq_nonneg _
    exact le_trans (not_le.mp hu).le (by positivity)

end
end ConstrainedZeta.Hidden.Endpoint
