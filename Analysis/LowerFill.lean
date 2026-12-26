import Analysis.LowerReserve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Volume II A §2.4. The common filling measure and its two tail laws. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section
variable {L δ a B η x y z : ℝ}

private def piece (a b : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a b)).withDensity (fun x => ENNReal.ofReal (f x))

private theorem piece_finite (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsFiniteMeasure (piece a b f) :=
  isFiniteMeasure_withDensity_ofReal (hf.integrableOn_Ioc (μ := volume) (a := a)
    (b := b)).hasFiniteIntegral

private theorem piece_support (a b : ℝ) (f : ℝ → ℝ) :
    ∀ᵐ x ∂piece a b f, x ∈ Ioc a b :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem piece_tail (a b : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    (piece a b f).real (Ioi z) =
      (∫⁻ x in Ioc (max a z) b, ENNReal.ofReal (f x)).toReal := by
  rw [Measure.real, piece, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi]

private theorem piece_eval {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x ∈ Ioc z b, 0 ≤ f x) :
    (piece a b f).real (Ioi z) = ∫ x in z..b, f x := by
  rw [piece_tail, max_eq_right ha, intervalIntegral.integral_of_le hb]
  symm
  apply integral_eq_lintegral_of_nonneg_ae _ hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hp x hx

/-- Constant density near δ, followed by the derivative of a reversed power law.
Values at individual endpoints do not affect either absolutely continuous piece. -/
def fillLaw (d : ℕ) (L δ a B η : ℝ) : Measure ℝ :=
  piece δ a (fun _ => (d:ℝ)/L) +
  piece a B (fun t => (d:ℝ)/L * ((B-t)/L + η)^(d-1))

instance fillLaw_finite (d : ℕ) (L δ a B η : ℝ) : IsFiniteMeasure (fillLaw d L δ a B η) := by
  unfold fillLaw
  have hc := piece_finite δ a (show Continuous (fun _ : ℝ => (d:ℝ)/L) from continuous_const)
  have ht := piece_finite a B (show Continuous (fun t : ℝ => (d:ℝ)/L * ((B-t)/L + η)^(d-1))
    by fun_prop)
  infer_instance

private theorem fillLaw_Ioc (d : ℕ) (L η : ℝ) (hδ : δ ≤ a) (ha : a ≤ B) :
    ∀ᵐ x ∂fillLaw d L δ a B η, x ∈ Ioc δ B := by
  rw [fillLaw, ae_add_measure_iff]
  constructor
  · filter_upwards [piece_support δ a (fun _ => (d:ℝ)/L)] with t ht
    exact ⟨ht.1, ht.2.trans ha⟩
  · filter_upwards [piece_support a B (fun t => (d:ℝ)/L * ((B-t)/L + η)^(d-1))] with t ht
    exact ⟨hδ.trans_lt ht.1, ht.2⟩

theorem fillLaw_support (d : ℕ) (L η : ℝ) (hδ : δ ≤ a) (ha : a ≤ B) :
    ∀ᵐ x ∂fillLaw d L δ a B η, x ∈ Icc δ B := by
  filter_upwards [fillLaw_Ioc d L η hδ ha] with t ht using Ioc_subset_Icc_self ht

private theorem fillLaw_tail (d : ℕ) (L δ a B η z : ℝ) :
    (fillLaw d L δ a B η).real (Ioi z) =
      (piece δ a (fun _ => (d:ℝ)/L)).real (Ioi z) +
      (piece a B (fun t => (d:ℝ)/L * ((B-t)/L + η)^(d-1))).real (Ioi z) := by
  have hc := piece_finite δ a (show Continuous (fun _ : ℝ => (d:ℝ)/L) from continuous_const)
  have ht := piece_finite a B (show Continuous (fun t : ℝ => (d:ℝ)/L * ((B-t)/L + η)^(d-1))
    by fun_prop)
  exact measureReal_add_apply

theorem fillLaw_far (d : ℕ) (hL : 0 < L) (hη : 0 ≤ η) (haz : a ≤ z) (hz : z ≤ B)
    (δ : ℝ) : (fillLaw d L δ a B η).real (Ioi z) = ((B-z)/L+η)^d - η^d := by
  have hz' : a ≤ max δ z := haz.trans (le_max_right _ _)
  rw [fillLaw_tail, piece_tail, Ioc_eq_empty_of_le hz']
  simp only [Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero, zero_add]
  rw [piece_eval haz hz (by fun_prop) (by
    intro t ht
    have hp := sub_nonneg.mpr ht.2
    positivity)]
  let F (t : ℝ) := -(((B-t)/L + η)^d)
  have hder (t : ℝ) (_ : t ∈ uIcc z B) :
      HasDerivAt F ((d:ℝ)/L * ((B-t)/L + η)^(d-1)) t := by
    have hsub : HasDerivAt (fun y : ℝ => B - y) (-1) t := by
      simpa using (hasDerivAt_const t B).fun_sub (hasDerivAt_id' t)
    have h := (((hsub.div_const L).add_const η).fun_pow d).neg
    rw [show (d:ℝ)/L * ((B-t)/L + η)^(d-1) =
      -((d:ℝ) * ((B-t)/L + η)^(d-1) * (-1/L)) by ring]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [F, sub_self, zero_div, zero_add]
  ring

theorem fillLaw_near (d : ℕ) (hL : 0 < L) (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ a)
    (B η : ℝ) : (fillLaw d L δ a B η).real (Ioi x) =
      (fillLaw d L δ a B η).real (Ioi y) + d*(y-x)/L := by
  have h : 0 ≤ (d:ℝ)/L := by positivity
  rw [fillLaw_tail, fillLaw_tail,
    piece_eval hx (hxy.trans hy) continuous_const (fun _ _ => h),
    piece_eval (hx.trans hxy) hy continuous_const (fun _ _ => h),
    piece_tail, piece_tail, max_eq_left (hxy.trans hy), max_eq_left hy,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

theorem fillLaw_mass (d : ℕ) (hL : 0 < L) (hδ : δ ≤ a) (ha : a ≤ B) (hη : 0 ≤ η) :
    (fillLaw d L δ a B η).real univ = fillMass d L δ a B η := by
  have hm : ∀ᵐ x ∂fillLaw d L δ a B η, x ∈ Ioi δ := by
    filter_upwards [fillLaw_Ioc d L η hδ ha] with x hx using hx.1
  have he : Ioi δ =ᵐ[fillLaw d L δ a B η] univ := by
    filter_upwards [hm] with x hx
    exact propext ⟨fun _ => mem_univ x, fun _ => hx⟩
  rw [← measureReal_congr he, fillLaw_near d hL le_rfl hδ le_rfl B η,
    fillLaw_far d hL hη le_rfl ha δ, fillMass]
  ring

end
end ConstrainedZeta.Hidden.Endpoint
