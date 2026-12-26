import Analysis.LowerQuantile
import Analysis.LowerRadius
import Analysis.LowerGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Volume II A §2.4. Realize a target distribution at the upper corner of the cube. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

def radialMap (μ : Measure ℝ) (δ : ℝ) (d : ℕ) (x : Point d) :=
  radialQuantile μ δ d (cornerRadius x)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ B L : ℝ} {d : ℕ} {x : Point d}

theorem radialMap_mem (hB : δ ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) (hx : x ∈ cube d) :
    radialMap μ δ d x ∈ Icc δ B :=
  radialQuantile_mem hB hs d (cornerRadius_mem hx)

theorem radialMap_zero (hd : 0 < d) (hB : δ ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) :
    radialMap μ δ d 0 = δ := by
  rw [radialMap, cornerRadius_zero hd, radialQuantile_one hB hs]

theorem radialMap_lip (hd : 0 < d) (hB : δ ≤ B) (hL : 0 < L)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B)
    (hm : ∀ x y : ℝ, δ ≤ x → x < y → y ≤ B →
      tailRoot μ d y + (y-x)/L ≤ tailRoot μ d x) :
    LipschitzOnWith (NNReal.mk L hL.le) (radialMap μ δ d) (cube d) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hi := (cornerRadius_lip d).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at hi
  exact ((radialQuantile_lip hd hB hL hs hm).dist_le_mul _ (cornerRadius_mem hx)
    _ (cornerRadius_mem hy)).trans (mul_le_mul_of_nonneg_left hi hL.le)

theorem radialMap_plateau (hd : 0 < d) (hB : δ ≤ B)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B)
    (hp : d*δ/L ≤ μ.real (Iic δ)) (hx : x ∈ cube d) (hn : ‖x‖ ≤ δ/L) :
    radialMap μ δ d x = δ := by
  have ht' : 1 - cornerRadius x ≤ δ/L := (sub_le_comm.mp (cornerRadius_lower hd x)).trans hn
  obtain ⟨h₀, h₁⟩ := cornerRadius_mem hx
  have hg := unit_power_diff d h₀ h₁ le_rfl
  rw [one_pow] at hg
  apply radialQuantile_plateau hB hs (cornerRadius_mem hx)
  refine hg.trans ((mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg d)).trans ?_)
  rwa [← mul_div_assoc]

/-- The ordinary inverse is continuous by composing the radial quantile with
the inverse radius transform, so its existing push-forward theorem applies. -/
theorem radialMap_map (hd : 0 < d) (hB : δ ≤ B) (hL : 0 < L)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B)
    (hm : ∀ x y : ℝ, δ ≤ x → x < y → y ≤ B →
      tailRoot μ d y + (y-x)/L ≤ tailRoot μ d x) :
    (uniformCube d).map (radialMap μ δ d) = μ := by
  let R := fun u : ℝ => (1-u) ^ ((d:ℝ)⁻¹)
  have hR : Continuous R :=
    (continuous_const.sub continuous_id').rpow_const (fun _ => .inr (by positivity))
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : R u ^ d = 1-u :=
    Real.rpow_inv_natCast_pow (sub_nonneg.mpr hu.2) hd.ne'
  have hi : MapsTo R (Icc 0 1) (Icc 0 1) := by
    intro u hu
    refine ⟨Real.rpow_nonneg (sub_nonneg.mpr hu.2) _, ?_⟩
    apply le_of_pow_le_pow_left₀ hd.ne' zero_le_one
    rw [he u hu, one_pow]
    exact sub_le_self _ hu.1
  have hc : ContinuousOn (inverseLaw μ δ) (Icc 0 1) := by
    apply ((radialQuantile_lip hd hB hL hs hm).continuousOn.comp hR.continuousOn hi).congr
    intro u hu
    rw [Function.comp_apply, radialQuantile, he u hu, sub_sub_cancel]
  have hf : Measurable (fun x : Point d => 1 - (cornerRadius x)^d) :=
    measurable_const.sub (((cornerRadius_lip d).continuous.pow d).measurable)
  have hg : AEMeasurable (inverseLaw μ δ)
      ((uniformCube d).map (fun x => 1 - (cornerRadius x)^d)) := by
    rw [cornerRadius_map hd]
    exact hc.aemeasurable measurableSet_Icc
  change (uniformCube d).map (inverseLaw μ δ ∘ (fun x => 1 - (cornerRadius x)^d)) = μ
  rw [← AEMeasurable.map_map_of_aemeasurable hg hf.aemeasurable, cornerRadius_map hd]
  exact inverseLaw_map hB hs hc

end
end ConstrainedZeta.Hidden.Endpoint
