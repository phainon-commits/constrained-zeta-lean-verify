import Analysis.EndpointCube
import Analysis.AverageSupport

/-! Volume II A7, first two moments and the mean violation. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ}

def variance (μ : Measure Ω) (f : Ω → ℝ) :=
  moment μ f 2 - (∫ x, f x ∂μ)^2

theorem UnitLaw.integrable_shift_sq (h : UnitLaw μ f) (a : ℝ) :
    Integrable (fun x => (f x - a)^2) μ := by
  have he (x : Ω) : (f x - a)^2 = (Polynomial.X - Polynomial.C a).eval (f x) ^ 2 := by
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  simp_rw [he]
  exact h.integrable_sq _

theorem UnitLaw.center (h : UnitLaw μ f) (a : ℝ) :
    (∫ x, (f x - a)^2 ∂μ) = variance μ f + ((∫ x, f x ∂μ) - a)^2 := by
  have hi : Integrable f μ := by simpa using h.integrable_pow 1
  have hj := hi.const_mul (2*a)
  have he (x : Ω) : (f x-a)^2 = f x ^ 2 - 2*a*f x + a^2 := by ring
  simp_rw [he]
  have hi' : Integrable (fun x => f x^2 - 2*a*f x) μ := (h.integrable_pow 2).sub hj
  rw [integral_add hi' (integrable_const _), integral_sub (h.integrable_pow 2) hj,
      integral_const_mul, integral_const, probReal_univ, one_smul, variance, moment]
  ring

variable {A X : Type*} [MeasurableSpace A] [MetricSpace X] {π : Measure A}
  [IsProbabilityMeasure π] {b : A → X → ℝ} {L : NNReal}

theorem average_lip (hm : ∀ x, Measurable (fun a => b a x))
    (hu : ∀ a x, b a x ∈ Set.Icc (0:ℝ) 1) (hl : ∀ a, LipschitzWith L (b a)) :
    LipschitzWith L (averageViolation π b) ∧
    ∀ x, averageViolation π b x ∈ Set.Icc (0:ℝ) 1 := by
  have hi (x : X) : Integrable (fun a => b a x) π := by
    refine Integrable.of_bound (hm x).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu a x).1]
    exact (hu a x).2
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, averageViolation, averageViolation, ← integral_sub (hi x) (hi y),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb : (fun a => ‖b a x - b a y‖) ≤ (fun _ => (L : ℝ) * dist x y) := by
      intro a
      change ‖b a x - b a y‖ ≤ (L : ℝ) * dist x y
      rw [← dist_eq_norm]
      exact (hl a).dist_le_mul x y
    simpa using integral_mono ((hi x).sub (hi y)).norm (integrable_const _) hb
  · intro x
    exact ⟨integral_nonneg fun a => (hu a x).1, by
      simpa [averageViolation] using integral_mono (hi x) (integrable_const (1:ℝ))
        (fun a => (hu a x).2)⟩

end
end ConstrainedZeta.Hidden.Endpoint
