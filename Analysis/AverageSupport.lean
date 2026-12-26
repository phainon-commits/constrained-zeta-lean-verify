import Analysis.AverageJet

/-! Volume II A §1. Realizing unit-valued violations and detecting common zeros. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open MeasureTheory
noncomputable section

/-- The residual realizing a unit-valued violation at exponent parameter 1 and scale 2. -/
def unitResidual {X : Type*} (f : X → ℝ) (x : X) : ℝ :=
  -Real.log (1 - f x / 2)

theorem unitResidual_spec {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hunit : ∀ x, f x ∈ Set.Icc 0 1) :
    Continuous (unitResidual f) ∧ (∀ x, 0 ≤ unitResidual f x) ∧
      (∀ x, 2 * (1 - Real.exp ((-1 : ℝ) * unitResidual f x)) = f x) := by
  have hpos (x : X) : 0 < 1 - f x / 2 := by linarith [(hunit x).2]
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous (fun x => 1 - f x / 2) :=
      continuous_const.sub (hf.div_const _)
    apply continuous_iff_continuousAt.mpr
    intro x
    have hlog := (Real.continuousAt_log (hpos x).ne').comp_of_eq (hc.continuousAt (x := x)) rfl
    exact hlog.neg
  · intro x
    exact neg_nonneg.mpr (Real.log_nonpos (hpos x).le (by linarith [(hunit x).1]))
  · intro x
    rw [unitResidual, neg_one_mul, neg_neg, Real.exp_log (hpos x)]
    ring

/-- The mean violation at a candidate under the probability law on constraints. -/
def averageViolation {A X : Type*} [MeasurableSpace A] (π : Measure A)
    (b : A → X → ℝ) (x : X) : ℝ :=
  ∫ a, b a x ∂π

theorem no_common_zero_of_average_pos {A X : Type*} [MeasurableSpace A]
    {π : Measure A} {b : A → X → ℝ}
    (hpos : ∀ x, 0 < averageViolation π b x) :
    ¬ ∃ x, ∀ a, b a x = 0 := by
  rintro ⟨x, hx⟩
  have hz : averageViolation π b x = 0 := by simp [averageViolation, hx]
  exact (hpos x).ne' hz

/-- A continuous nonnegative violation on the constraint space has zero average
exactly when every constraint has zero violation, provided the law has full support. -/
theorem averageViolation_eq_zero_iff {A X : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {π : Measure A} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {b : A → X → ℝ} {x : X} (hcont : Continuous (fun a => b a x))
    (hunit : ∀ a, b a x ∈ Set.Icc 0 1) :
    averageViolation π b x = 0 ↔ ∀ a, b a x = 0 := by
  have hnonneg : 0 ≤ fun a => b a x := fun a => (hunit a).1
  have hint : Integrable (fun a => b a x) π := by
    apply Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hunit a).1]
      exact (hunit a).2
  constructor
  · intro hzero a
    by_contra ha
    have hpos := integral_pos_of_integrable_nonneg_nonzero hcont hint hnonneg ha
    exact hpos.ne' hzero
  · intro hz
    simp [averageViolation, hz]

/-- On a compact candidate space, absence of a common zero yields a uniform positive
lower bound on the continuous average when the constraint law has full support. -/
theorem exists_pos_le_averageViolation_of_no_common_zero {A X : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace X] [CompactSpace X]
    {π : Measure A} [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {b : A → X → ℝ}
    (hcont : ∀ x, Continuous (fun a => b a x)) (hunit : ∀ a x, b a x ∈ Set.Icc 0 1)
    (haverage : Continuous (averageViolation π b))
    (hzero : ¬ ∃ x, ∀ a, b a x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ averageViolation π b x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, zero_lt_one, fun x => (hX.false x).elim⟩
  · have hpos (x : X) : 0 < averageViolation π b x := by
      have hn : 0 ≤ averageViolation π b x := integral_nonneg (fun a => (hunit a x).1)
      refine lt_of_le_of_ne hn fun he => hzero ⟨x, ?_⟩
      exact (averageViolation_eq_zero_iff (hcont x) (fun a => hunit a x)).mp he.symm
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty haverage.continuousOn
    exact ⟨averageViolation π b x, hpos x, fun y => hx (Set.mem_univ y)⟩

/-- A zero-weight constraint can rule out every candidate despite an identically
zero average. The candidate space is a singleton and the constraint space is discrete. -/
theorem zero_weight_common_zero_counterexample :
    ∃ b : Bool → Unit → ℝ,
      (∀ a x, b a x ∈ Set.Icc 0 1) ∧
      (∀ x, Continuous (fun a => b a x)) ∧
      (Measure.dirac false : Measure Bool) {true} = 0 ∧
      (∀ x, averageViolation (Measure.dirac false) b x = 0) ∧
      (¬ ∃ x, ∀ a, b a x = 0) := by
  refine ⟨fun a _ => if a then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x
    cases a <;> norm_num
  · intro x
    exact continuous_of_discreteTopology
  · simp
  · intro x
    simp [averageViolation, integral_dirac]
  · rintro ⟨x, hx⟩
    simpa using hx true

end
end ConstrainedZeta.Hidden


