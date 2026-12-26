import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Choose.Basic

/-! Integration of a one-sided power using lower bounds for the distribution function. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory
open scoped Interval

/-- At degree zero the kernel is the indicator of the closed lower tail. -/
noncomputable def kernel (j : ℕ) (t v : ℝ) : ℝ :=
  if v ≤ t then (t - v) ^ j else 0

private theorem measurable_kernel {X : Type*} [MeasurableSpace X] {t f : X → ℝ}
    (ht : Measurable t) (hf : Measurable f) (j : ℕ) :
    Measurable (fun x => kernel j (t x) (f x)) :=
  Measurable.ite (measurableSet_le hf ht) ((ht.sub hf).pow_const j) measurable_const

private theorem kernel_abs_le (j : ℕ) {t v δ : ℝ}
    (hv : 0 ≤ v) (htδ : t ≤ δ) (hδ : 0 ≤ δ) : |kernel j t v| ≤ δ ^ j := by
  by_cases h : v ≤ t
  · rw [kernel, if_pos h, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h) _)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) ((sub_le_self _ hv).trans htδ) j
  · simp [kernel, if_neg h, pow_nonneg hδ]

theorem integrable_kernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) : Integrable (fun x => kernel j δ (f x)) μ := by
  apply Integrable.of_bound (measurable_kernel measurable_const hm j).aestronglyMeasurable (δ ^ j)
  filter_upwards [hn] with x hx
  simpa only [Real.norm_eq_abs] using kernel_abs_le j hx le_rfl hδ

private theorem integrable_kernel_prod {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    Integrable (fun p : ℝ × X => kernel j p.1 (f p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) δ)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) δ)
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change volume.restrict (Set.Ioc (0 : ℝ) δ) Set.univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  change Integrable _ (ν.prod μ)
  apply Integrable.of_bound
    (measurable_kernel measurable_fst (hm.comp measurable_snd) j).aestronglyMeasurable (δ ^ j)
  have ht : ∀ᵐ t ∂ν, t ∈ Set.Ioc (0 : ℝ) δ := ae_restrict_mem measurableSet_Ioc
  have ht' : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Set.Ioc (0 : ℝ) δ :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae ht
  have hn' : ∀ᵐ p ∂ν.prod μ, 0 ≤ f p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hn
  filter_upwards [ht', hn'] with p hp hv
  simpa only [Real.norm_eq_abs, Function.comp_apply] using kernel_abs_le j hv hp.2 hδ

private theorem intervalIntegral_kernel (j : ℕ) {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) :
    (∫ t in 0..δ, kernel j t v) = kernel (j + 1) δ v / (j + 1 : ℝ) := by
  by_cases h : v ≤ δ
  · have hk : (fun t => kernel j t v) = (Set.Ici v).indicator (fun t => (t - v) ^ j) := by
      funext t
      simp only [kernel, Set.indicator, Set.mem_Ici]
    have hset : Set.Ici v ∩ Set.Icc 0 δ = Set.Icc v δ := by
      ext t
      exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hv.trans ht.1, ht.2⟩⟩
    rw [hk, intervalIntegral.integral_of_le hδ, ← integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ j) v, integral_pow]
    simp [kernel, h]
  · rw [kernel, if_neg h, zero_div, intervalIntegral.integral_of_le hδ]
    calc
      _ = ∫ _ in Set.Ioc (0 : ℝ) δ, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact if_neg (fun hvt => h (hvt.trans ht.2))
      _ = 0 := integral_zero _ _

private theorem integral_model (d j : ℕ) {L δ : ℝ} (hL : 0 < L) :
    (∫ t in 0..δ, (t / L) ^ d * t ^ j / ((d + j).choose j : ℝ)) =
      ((δ / L) ^ d * δ ^ (j + 1) / ((d + (j + 1)).choose (j + 1) : ℝ)) / (j + 1 : ℝ) := by
  have hN : (d + (j + 1)).choose (j + 1) * (j + 1) = (d + j).choose j * (d + j + 1) := by
    rw [← Nat.add_assoc]
    exact (Nat.choose_succ_right_eq (d + j + 1) j).trans (Nat.choose_mul_succ_eq (d + j) j).symm
  have hC : ((d + (j + 1)).choose (j + 1) : ℝ) * (j + 1) =
      ((d + j).choose j : ℝ) * (d + j + 1) := by exact_mod_cast hN
  have hrewrite (t : ℝ) : (t / L) ^ d * t ^ j / ((d + j).choose j : ℝ) =
      (L ^ d * ((d + j).choose j : ℝ))⁻¹ * t ^ (d + j) := by
    rw [div_pow, pow_add]
    ring
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
  have hc : 0 < ((d + j).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left j d)
  have hc' : 0 < ((d + (j + 1)).choose (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (j + 1) d)
  have hj : 0 < (j + 1 : ℝ) := by positivity
  have hz : 0 < (d + j + 1 : ℝ) := by positivity
  calc
    _ = δ ^ (d + j + 1) / (L ^ d * (((d + j).choose j : ℝ) * (d + j + 1))) := by
      field_simp [hL.ne', hc.ne', hz.ne']
    _ = _ := by
      rw [← hC, Nat.add_assoc, pow_add, div_pow]
      field_simp [hL.ne', hc'.ne', hj.ne']

/-- A power-law lower tail gives a binomial-coefficient lower bound for the kernel integral. -/
theorem kernel_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) {d : ℕ} {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ)
    (hvol : ∀ t : ℝ, 0 ≤ t → t ≤ δ → (t / L) ^ d ≤ μ.real {x | f x ≤ t}) (j : ℕ) :
    (δ / L) ^ d * δ ^ j / ((d + j).choose j : ℝ) ≤ ∫ x, kernel j δ (f x) ∂μ := by
  induction j generalizing δ with
  | zero =>
    have heq : (fun x => kernel 0 δ (f x)) = {x | f x ≤ δ}.indicator (1 : X → ℝ) := by
      funext x
      simp only [kernel, pow_zero, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [heq, integral_indicator_one (measurableSet_le hm measurable_const)]
    simpa using hvol δ hδ le_rfl
  | succ j ih =>
    have hj : 0 < (j + 1 : ℝ) := by positivity
    have hprod := integrable_kernel_prod μ hm hn hδ j
    have hintegral : (∫ t in 0..δ, ∫ x, kernel j t (f x) ∂μ) =
        (∫ x, kernel (j + 1) δ (f x) ∂μ) / (j + 1 : ℝ) := by
      have hs : Integrable (Function.uncurry fun t x => kernel j t (f x))
          ((volume.restrict (Set.uIoc (0 : ℝ) δ)).prod μ) := by
        rw [Function.uncurry_def, Set.uIoc_of_le hδ]
        exact hprod
      rw [intervalIntegral_integral_swap hs, ← integral_div]
      exact integral_congr_ae (hn.mono fun x hx => intervalIntegral_kernel j hx hδ)
    have hmodel : IntervalIntegrable (fun t => (t / L) ^ d * t ^ j / ((d + j).choose j : ℝ))
        volume 0 δ := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hk : IntervalIntegrable (fun t => ∫ x, kernel j t (f x) ∂μ) volume 0 δ := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le hδ]
      exact hprod.integral_prod_left
    apply (div_le_div_iff_of_pos_right hj).mp
    rw [← integral_model d j hL, ← hintegral]
    exact intervalIntegral.integral_mono_on hδ hmodel hk fun t ht =>
      ih ht.1 (fun u hu hut => hvol u hu (hut.trans ht.2))

end ConstrainedZeta.Hidden.Endpoint
