import Analysis.EndpointIntegral
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! One-dimensional baseline domination and the necessary half of A5. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

variable {L a b δ : ℝ} {k : ℕ} {f g : ℝ → ℝ}

def baseLaw (L a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal L⁻¹ • volume.restrict (Icc a b)

theorem baseLaw_le_map (hL : 0 < L)
    (hf : LipschitzOnWith ⟨L,hL.le⟩ f (Icc 0 1))
    (hr : f '' Icc 0 1 = Icc a b) :
    baseLaw L a b ≤ (volume.restrict (Icc 0 1)).map f := by
  have hm := hf.continuousOn.aemeasurable (μ := volume) measurableSet_Icc
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [baseLaw, Measure.smul_apply, Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply hs, Measure.restrict_apply' measurableSet_Icc]
  let t := f ⁻¹' s ∩ Icc 0 1
  have him : s ∩ Icc a b = f '' t := by
    unfold t
    rw [← hr, image_preimage_inter]
  have hh := (hf.mono (show t ⊆ Icc 0 1 from inter_subset_right)).hausdorffMeasure_image_le
    (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at hh
  rw [him, smul_eq_mul, ENNReal.ofReal_inv_of_pos hL]
  exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mpr
    (hh.trans_eq (congrArg (fun c : ℝ≥0∞ => c * volume t)
      (@ENNReal.ofReal_coe_nnreal (⟨L,hL.le⟩ : ℝ≥0)).symm))


theorem baseLaw_integral (hL : 0 < L) (hab : a ≤ b) (p : ℝ → ℝ) :
    (∫ x, p x ∂baseLaw L a b) = (∫ x in a..b, p x) / L := by
  rw [baseLaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hL).le,
    smul_eq_mul, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc,
    div_eq_inv_mul]

theorem model_one_eq (hk : 0 < k) (hδ : 0 < δ) (hu : δ < 1) (hL : 0 < L) :
    J k 1 L δ = (∫ x in (0:ℝ)..δ, endpoint k δ 1 x) / L := by
  rw [J_eq_model hk (by decide) hL hδ hu]
  change (∫ x in (0:ℝ)..δ, endpoint k δ 1 x * (1-x/1)^0 * density 1 L x) = _
  simp only [density, pow_zero, mul_one, Nat.cast_one, Nat.sub_self, pow_one,
    one_div, ← div_eq_mul_inv, intervalIntegral.integral_div]

theorem map_lower (hL : 0 < L)
    (hf : LipschitzOnWith ⟨L,hL.le⟩ f (Icc 0 1))
    (hr : f '' Icc 0 1 = Icc a b) (hab : a ≤ b)
    {p : ℝ → ℝ} (hp : Continuous p) (hn : ∀ x ∈ Icc a b, 0 ≤ p x) :
    (∫ x in a..b, p x) / L ≤ ∫ x in (0:ℝ)..1, p (f x) := by
  have hm := hf.continuousOn.aemeasurable (μ := volume) measurableSet_Icc
  have hi : Integrable p ((volume.restrict (Icc 0 1)).map f) := by
    rw [integrable_map_measure hp.aestronglyMeasurable hm]
    exact (hp.comp_continuousOn hf.continuousOn).integrableOn_Icc
  have ha : ∀ᵐ x ∂(volume.restrict (Icc 0 1)).map f, 0 ≤ p x := by
    rw [ae_map_iff hm (measurableSet_le measurable_const hp.measurable)]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hn _ (hr ▸ mem_image_of_mem f hx)
  have he := integral_mono_measure (baseLaw_le_map hL hf hr) ha hi
  rw [baseLaw_integral hL hab, integral_map hm hp.aestronglyMeasurable] at he
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact he

theorem a5_necessary (hk : 0 < k) (hδ : 0 < δ) (hu : δ < 1) (hL : 0 < L)
    (hf : LipschitzOnWith ⟨L,hL.le⟩ f (Icc 0 1)) (hr : f '' Icc 0 1 = Icc 0 1)
    (hg : LipschitzOnWith ⟨L,hL.le⟩ g (Icc 0 1)) (hs : g '' Icc 0 1 = Icc δ 1)
    (hm : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      (∫ x in (0:ℝ)..1, f x ^ i) = ∫ x in (0:ℝ)..1, g x ^ i) :
    J k 1 L δ ≤ 1 - (1-δ)/L := by
  let p := endpoint k δ 1
  have hp : Continuous p := continuous_endpoint _ _ _
  have he : (∫ x in (0:ℝ)..1, p (f x)) = ∫ x in (0:ℝ)..1, p (g x) := by
    let P := endpointPolynomial k δ 1
    have hex (x : ℝ) : p x = ∑ i ∈ Finset.range (k+1), P.coeff i * x ^ i :=
      (eval_endpointPolynomial k δ 1 x).symm.trans (eval_range _ (natDegree_endpointPolynomial _ _ _) x)
    have hi {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) (i : ℕ) :
        IntervalIntegrable (fun x => P.coeff i * v x ^ i) volume 0 1 :=
      ((continuousOn_const (c := P.coeff i)).mul (hv.pow i)).intervalIntegrable_of_Icc zero_le_one
    simp_rw [hex]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hi hf.continuousOn i),
      intervalIntegral.integral_finsetSum (fun i _ => hi hg.continuousOn i)]
    refine Finset.sum_congr rfl fun i h => ?_
    by_cases hi0 : i = 0
    · simp [hi0]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hm i (Nat.one_le_iff_ne_zero.mpr hi0) (Nat.le_of_lt_succ (Finset.mem_range.mp h))]
  have h1 := map_lower hL hf hr zero_le_one hp (fun _ hx => endpoint_nonneg k hu hx)
  have h2 := map_lower hL hg hs hu.le (continuous_const.sub hp : Continuous (fun x => 1-p x))
    (fun _ hx => sub_nonneg.mpr (endpoint_le_one k hu hx))
  simp only [Pi.sub_apply] at h2
  have hgi : IntervalIntegrable (fun x => p (g x)) volume 0 1 := (hp.comp_continuousOn hg.continuousOn).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hp.intervalIntegrable _ _),
      intervalIntegral.integral_sub intervalIntegrable_const hgi,
      intervalIntegral.integral_const, intervalIntegral.integral_const] at h2
  simp only [smul_eq_mul, mul_one, sub_zero] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable 0 δ)
    (hp.intervalIntegrable δ 1), add_div, he] at h1
  rw [model_one_eq hk hδ hu hL]
  rw [sub_div] at h2
  linarith

end
end ConstrainedZeta.Hidden.Endpoint
