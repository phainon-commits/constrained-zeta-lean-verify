import Analysis.A7Packing

/-! Volume II A §4. The mixed measure for the equality case of the variance bound. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

/-- Mix a measure with a point mass using the indicated real weight. -/
def mix {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X) (c : ℝ) : Measure X :=
  ENNReal.ofReal c • μ + ENNReal.ofReal (1 - c) • Measure.dirac p

theorem mix_prob {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    IsProbabilityMeasure (mix μ p c) := by
  constructor
  simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hc (sub_nonneg.mpr hc1),
    show c + (1 - c) = 1 by ring, ENNReal.ofReal_one]

theorem mix_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X) {c : ℝ} (hc : 0 ≤ c) {f : X → ℝ} (hi : Integrable f μ) (hm : Measurable f)
    (hp : f p = 0) : (∫ x, f x ∂mix μ p c) = c * ∫ x, f x ∂μ := by
  have hpoint : Integrable f (Measure.dirac p) :=
    integrable_dirac' hm.stronglyMeasurable (by simp)
  rw [mix, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
      (hpoint.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac' f p hm.stronglyMeasurable, hp, smul_zero, add_zero,
    ENNReal.toReal_ofReal hc, smul_eq_mul]

theorem mix_ball {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (p : X) {c d : ℝ} (hc : 0 ≤ c) (h : BallMass μ 1 d) :
    BallMass (mix μ p c) c d := by
  intro x r hr hr₁
  let S := Metric.ball x r
  have hμ : (ENNReal.ofReal c • μ) S ≠ ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S)
  have hp : (ENNReal.ofReal (1 - c) • Measure.dirac p) S ≠ ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac p) S)
  have hbase : r ^ d ≤ μ.real S := by simpa only [one_mul] using h x r hr hr₁
  change c * r ^ d ≤ (mix μ p c).real S
  rw [mix, measureReal_add_apply hμ hp, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc]
  exact (mul_le_mul_of_nonneg_left hbase hc).trans (le_add_of_nonneg_right measureReal_nonneg)

end
end ConstrainedZeta.Hidden.Endpoint
