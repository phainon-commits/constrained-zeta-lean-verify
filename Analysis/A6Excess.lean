import Analysis.AverageSupport
import Analysis.EndpointLayer

/-! Volume II A6. Reduction to the positive excess above a threshold. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace Ω] {π : Measure Ω}
  [IsProbabilityMeasure π] {b : Ω → X → ℝ} {γ τ : ℝ} {L : NNReal}

def excess (b : Ω → X → ℝ) (τ : ℝ) (a : Ω) (x : X) := max (b a x - τ) 0

omit [MeasurableSpace Ω] in
theorem excess_lip (τ : ℝ) (hl : ∀ a, LipschitzWith L (b a)) (a : Ω) :
    LipschitzWith L (excess b τ a) := by
  have h : LipschitzWith L (fun x => b a x - τ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_right]
    exact (hl a).dist_le_mul x y
  exact h.max_const _

omit [MetricSpace X] in
theorem excess_average (hτ : 0 ≤ τ) (hγ : τ < γ) (hb : ∀ a x, b a x ≤ 1)
    {x : X} (hm : γ ≤ averageViolation π b x) :
    γ ≤ 1 ∧ Integrable (fun a => excess b τ a x) π ∧
      γ - τ ≤ averageViolation π (excess b τ) x := by
  have hi : Integrable (fun a => b a x) π := by
    by_contra he
    exact (hτ.trans_lt hγ).not_ge (hm.trans_eq (integral_undef he))
  have hu : γ ≤ 1 := hm.trans (by
    simpa [averageViolation] using integral_mono hi (integrable_const (1:ℝ)) (fun a => hb a x))
  have hj : Integrable (fun a => b a x - τ) π := hi.sub (integrable_const _)
  have hk : Integrable (fun a => excess b τ a x) π := hj.pos_part
  refine ⟨hu,hk,?_⟩
  have hc := integral_mono hj hk (fun a => le_max_left _ _)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at hc
  exact (sub_le_sub hm le_rfl).trans hc

end
end ConstrainedZeta.Hidden.Endpoint
