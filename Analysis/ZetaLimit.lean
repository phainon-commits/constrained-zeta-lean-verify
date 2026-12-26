import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Topology

namespace ConstrainedZeta.Hidden

variable {X : Type*}

private theorem zero_prod_eq (r : ℕ → X → ℝ) (S : List ℕ) (x : X) :
    (S.map (fun i => if r i x = 0 then (1 : ℝ) else 0)).prod =
      if ∀ i ∈ S, r i x = 0 then 1 else 0 := by
  classical
  induction S with
  | nil => simp
  | cons i S ih =>
    simp only [List.map_cons, List.prod_cons, List.forall_mem_cons, ih]
    by_cases hi : r i x = 0 <;> by_cases hS : ∀ j ∈ S, r j x = 0 <;> simp [hi, hS]

/-- The product of the individual pass indicators equals the common pass indicator
after integration. Repeated indices are allowed. -/
theorem integral_zero_indicator_eq [MeasurableSpace X] (μ : Measure X)
    (r : ℕ → X → ℝ) (S : List ℕ) :
    (∫ x, Set.indicator {y | ∀ i ∈ S.toFinset, r i y = 0} (fun _ => (1 : ℝ)) x ∂μ) =
      ∫ x, (S.map (fun i => if r i x = 0 then (1 : ℝ) else 0)).prod ∂μ := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simpa [Set.indicator] using (zero_prod_eq r S x).symm

private theorem measurable_exp_prod [MeasurableSpace X] (r : ℕ → X → ℝ)
    (S : List ℕ) (hr : ∀ i ∈ S, Measurable (r i)) (t : ℝ) :
    Measurable (fun x => (S.map (fun i => Real.exp (-t * r i x))).prod) := by
  induction S with
  | nil => exact measurable_const
  | cons i S ih =>
    exact (Real.measurable_exp.comp (measurable_const.mul (hr i (by simp)))).mul
      (ih fun j hj => hr j (by simp [hj]))

private theorem exp_prod_bounds (r : ℕ → X → ℝ) (S : List ℕ) (x : X)
    (hr : ∀ i ∈ S, 0 ≤ r i x) {t : ℝ} (ht : 0 ≤ t) :
    (S.map (fun i => Real.exp (-t * r i x))).prod ∈ Set.Icc (0 : ℝ) 1 := by
  induction S with
  | nil => simp
  | cons i S ih =>
    obtain ⟨hl, hu⟩ := ih fun j hj => hr j (by simp [hj])
    exact ⟨mul_nonneg (Real.exp_nonneg _) hl,
      mul_le_one₀ (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ht) (hr i (by simp)))) hl hu⟩

private theorem tendsto_exp_residual (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t : ℝ => Real.exp (-t * a)) atTop (𝓝 (if a = 0 then 1 else 0)) := by
  by_cases h : a = 0
  · simp [h]
  · have ha' : 0 < a := lt_of_le_of_ne ha (fun hz => h hz.symm)
    simpa only [if_neg h, Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_mul_const_atTop_of_pos ha').2 tendsto_id))

private theorem tendsto_exp_prod (r : ℕ → X → ℝ) (S : List ℕ) (x : X)
    (hr : ∀ i ∈ S, 0 ≤ r i x) :
    Tendsto (fun t : ℝ => (S.map (fun i => Real.exp (-t * r i x))).prod) atTop
      (𝓝 ((S.map (fun i => if r i x = 0 then (1 : ℝ) else 0)).prod)) := by
  induction S with
  | nil => simp
  | cons i S ih =>
    simpa only [List.map_cons, List.prod_cons] using
      (tendsto_exp_residual (r i x) (hr i (by simp))).mul (ih fun j hj => hr j (by simp [hj]))

/-- The joint soft-pass moment tends to the measure of the common zero set. -/
theorem tendsto_integral_exp_neg_residual [MeasurableSpace X] (μ : Measure X)
    (r : ℕ → X → ℝ) (S : List ℕ) [IsProbabilityMeasure μ]
    (hrM : ∀ i ∈ S, Measurable (r i)) (hrN : ∀ i ∈ S, ∀ᵐ x ∂μ, 0 ≤ r i x) :
    Tendsto (fun t : ℝ => ∫ x, (S.map (fun i => Real.exp (-t * r i x))).prod ∂μ) atTop
      (𝓝 (∫ x, Set.indicator {y | ∀ i ∈ S.toFinset, r i y = 0} (fun _ => (1 : ℝ)) x ∂μ)) := by
  rw [integral_zero_indicator_eq]
  have hnonneg : ∀ᵐ x ∂μ, ∀ i ∈ S, 0 ≤ r i x := by
    rw [ae_all_iff]
    exact fun i => ae_all_iff.2 (hrN i)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun t => (measurable_exp_prod r S hrM t).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards [hnonneg] with x hx
    obtain ⟨hl, hu⟩ := exp_prod_bounds r S x hx ht
    exact (Real.norm_of_nonneg hl).trans_le hu
  · exact hnonneg.mono fun x hx => tendsto_exp_prod r S x hx

end ConstrainedZeta.Hidden

