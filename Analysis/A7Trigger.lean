import Analysis.A7Variance

/-! Volume II A7. Trigger the lower bound with the first two averaged derivatives. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace A] {μ : Measure X} [IsProbabilityMeasure μ]
  {π : Measure A} [IsProbabilityMeasure π] {w : A → X → ℝ}
  {L : NNReal} {c d b : ℝ}

omit [MetricSpace X] [BorelSpace X] in
theorem jet_mean_variance (μ : Measure X) [IsProbabilityMeasure μ]
    (π : Measure A) [IsProbabilityMeasure π] (hw : Measurable (Function.uncurry w))
    (hb : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) (b : ℝ) :
    let f := averageViolation π (fun a x => b * (1 - w a x))
    (∫ x, f x ∂μ) = b * (1 - averagedJet μ π w 1) ∧
    variance μ f = b^2 * (averagedJet μ π w 2 - (averagedJet μ π w 1)^2) := by
  let f := averageViolation π (fun a x => b * (1 - w a x))
  have he (x : X) : f x = b * (1 - ∫ a, w a x ∂π) := by
    have hm : Measurable (fun a => w a x) := hw.comp
      (show Measurable (fun a : A => (a,x)) from measurable_id.prodMk measurable_const)
    have hi : Integrable (fun a => w a x) π := by
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hb a x).1]
      exact (hb a x).2
    unfold f averageViolation
    rw [integral_const_mul, integral_sub (integrable_const _) hi]
    simp
  have hz : averagedJet μ π w 0 = 1 := by rw [averagedJet_eq μ π w hw hb]; simp
  have hm : (∫ x, f x ∂μ) = b * (1 - averagedJet μ π w 1) := by
    simp_rw [he]
    have hp := averaged_moment_conversion μ π w hw hb b 1
    norm_num [Finset.sum_range_succ, hz] at hp
    rw [hp]
    ring
  refine ⟨hm, ?_⟩
  change moment μ f 2 - (∫ x, f x ∂μ)^2 = _
  rw [hm, moment]
  simp_rw [he]
  rw [averaged_moment_conversion μ π w hw hb b 2]
  norm_num [Finset.sum_range_succ, hz, Nat.choose]
  ring

theorem BallMass.jet_lower_bound (h : BallMass μ c d) (hc : 0 < c) (hd : 0 < d)
    (hL : 1 ≤ (L:ℝ)) (π : Measure A) [IsProbabilityMeasure π]
    (hw : Measurable (Function.uncurry w)) (hb : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ a x, b * (1 - w a x) ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ a, LipschitzWith L (fun x => b * (1 - w a x))) (x : X) :
    b * (1 - averagedJet μ π w 1) -
      ((d+1)*(d+2)*(L:ℝ)^d*(b^2 * (averagedJet μ π w 2 - (averagedJet μ π w 1)^2))/
        (2*c))^(1/(d+2)) ≤ averageViolation π (fun a x => b * (1 - w a x)) x := by
  have hm (y : X) : Measurable (fun a => b * (1 - w a y)) := by
    have hm : Measurable (fun a => w a y) := hw.comp
      (show Measurable (fun a : A => (a,y)) from measurable_id.prodMk measurable_const)
    exact measurable_const.mul (measurable_const.sub hm)
  have hp := average_lip (π := π) hm hu hl
  have he := jet_mean_variance μ π hw hb b
  rw [← he.1, ← he.2]
  exact h.A7 hc hd hL hp.1 hp.2 x

omit [BorelSpace X] in
theorem BallMass.open_pos (h : BallMass μ c d) (hc : 0 < c) : μ.IsOpenPosMeasure := by
  constructor
  rintro s hs ⟨x,hx⟩ hz
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs x hx
  have hp := lt_min hr zero_lt_one
  have hb := h x (min r 1) hp (min_le_right _ _)
  have hm := measureReal_mono (μ := μ)
    ((Metric.ball_subset_ball (min_le_left r 1)).trans hr')
  have hn : 0 < μ.real s := lt_of_lt_of_le (by positivity) (hb.trans hm)
  simp [Measure.real, hz] at hn

omit [BorelSpace X] in
theorem BallMass.zero_variance (h : BallMass μ c d) (hc : 0 < c)
    {f : X → ℝ} (hf : UnitLaw μ f) (hl : Continuous f) (hv : variance μ f = 0)
    (x : X) : f x = ∫ y, f y ∂μ := by
  have := h.open_pos hc
  let m := ∫ y, f y ∂μ
  by_contra he
  have hne : (f x - m)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr he)
  have hj := integral_pos_of_integrable_nonneg_nonzero
    ((hl.sub (continuous_const (y := m))).pow 2) (hf.integrable_shift_sq m)
    (fun y => sq_nonneg _) hne
  change 0 < ∫ y, (f y - m)^2 ∂μ at hj
  rw [hf.center, hv] at hj
  simp [m] at hj

end
end ConstrainedZeta.Hidden.Endpoint
