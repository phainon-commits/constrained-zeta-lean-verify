import Analysis.EndpointLayer

/-! The exact layer integral for the quadratic endpoint kernel. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory
open scoped Interval

private theorem a7_integral_kernel_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hm : Measurable f) (t : ℝ) :
    (∫ x, kernel 0 t (f x) ∂μ) = μ.real {x | f x ≤ t} := by
  have hk : (fun x => kernel 0 t (f x)) = {x | f x ≤ t}.indicator (1 : Ω → ℝ) := by
    funext x
    simp only [kernel, pow_zero, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  rw [hk, integral_indicator_one (measurableSet_le hm measurable_const)]

private theorem a7_weight_integrable_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {u : ℝ} :
    Integrable (fun p : ℝ × Ω => (u - p.1) * kernel 0 p.1 (f p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) u)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) u)
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change volume.restrict (Set.Ioc (0 : ℝ) u) Set.univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hcomp : Measurable (fun p : ℝ × Ω => f p.2) := hm.comp measurable_snd
  have hk : Measurable (fun p : ℝ × Ω => kernel 0 p.1 (f p.2)) := by
    simp only [kernel, pow_zero]
    exact Measurable.ite (measurableSet_le hcomp measurable_fst) measurable_const measurable_const
  change Integrable _ (ν.prod μ)
  apply Integrable.of_bound ((measurable_const.sub measurable_fst).mul hk).aestronglyMeasurable u
  have ht : ∀ᵐ t ∂ν, t ∈ Set.Ioc (0 : ℝ) u := ae_restrict_mem measurableSet_Ioc
  have ht' : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Set.Ioc (0 : ℝ) u :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae ht
  filter_upwards [ht'] with p hp
  have htu : 0 ≤ u - p.1 := sub_nonneg.mpr hp.2
  have hz : |kernel 0 p.1 (f p.2)| ≤ 1 := by
    by_cases h : f p.2 ≤ p.1 <;> simp [kernel, h]
  change ‖(u - p.1) * kernel 0 p.1 (f p.2)‖ ≤ u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htu]
  calc
    _ ≤ (u - p.1) * 1 := mul_le_mul_of_nonneg_left hz htu
    _ ≤ u := by rw [mul_one]; exact sub_le_self _ hp.1.le

private theorem a7_weight_integral {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ t in (0 : ℝ)..u, (u - t) * kernel 0 t v) = kernel 2 u v / 2 := by
  by_cases h : v ≤ u
  · have hk : (fun t => (u - t) * kernel 0 t v) = (Set.Ici v).indicator (fun t => u - t) := by
      funext t
      by_cases ht : v ≤ t <;> simp [kernel, ht]
    have hset : Set.Ici v ∩ Set.Icc 0 u = Set.Icc v u := by
      ext t
      exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hv.trans ht.1, ht.2⟩⟩
    rw [hk, intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t) u, integral_id]
    simp [kernel, h]
  · rw [kernel, if_neg h, zero_div, intervalIntegral.integral_of_le hu]
    calc
      _ = ∫ _ in Set.Ioc (0 : ℝ) u, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        have ht' : ¬ v ≤ t := fun hvt => h (hvt.trans ht.2)
        simp [kernel, ht']
      _ = 0 := integral_zero _ _

/-- The lower distribution function with the linear endpoint weight is interval integrable. -/
theorem intervalIntegrable_cdf_weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun t => (u - t) * μ.real {x | f x ≤ t}) volume 0 u := by
  have hprod := a7_weight_integrable_prod μ hm (u := u)
  have heq (t : ℝ) : (∫ x, (u - t) * kernel 0 t (f x) ∂μ) =
      (u - t) * μ.real {x | f x ≤ t} := by
    rw [integral_const_mul, a7_integral_kernel_zero μ hm]
  simp_rw [← heq, intervalIntegrable_iff, Set.uIoc_of_le hu]
  exact hprod.integral_prod_left

/-- The quadratic endpoint kernel is exactly the integral of its lower distribution function. -/
theorem kernel_two_exact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hm : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, kernel 2 u (f x) ∂μ) = 2 * ∫ t in (0 : ℝ)..u, (u - t) * μ.real {x | f x ≤ t} := by
  have hprod := a7_weight_integrable_prod μ hm (u := u)
  have hs : Integrable (Function.uncurry fun t x => (u - t) * kernel 0 t (f x))
      ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod μ) := by
    rw [Function.uncurry_def, Set.uIoc_of_le hu]
    exact hprod
  have heq : (∫ t in (0 : ℝ)..u, (u - t) * μ.real {x | f x ≤ t}) =
      (∫ x, kernel 2 u (f x) ∂μ) / 2 := by
    simp_rw [← a7_integral_kernel_zero μ hm, ← integral_const_mul]
    rw [intervalIntegral_integral_swap hs, ← integral_div]
    exact integral_congr_ae (hn.mono fun x hx => a7_weight_integral hu hx)
  rw [heq]
  ring

end ConstrainedZeta.Hidden.Endpoint
