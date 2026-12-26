import Analysis.LowerRadius
import Analysis.LowerRho

/-! Volume II A §2.4. Cutting the plateau at the origin replaces a single atom
with the lower power-law density. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

variable {d : ℕ} {L δ : ℝ} {f : Point d → ℝ} {x : Point d}

def cutCone (f : Point d → ℝ) (L : ℝ) (x : Point d) : ℝ := min (f x) (L*‖x‖)

theorem cutCone_lip (hL : 0 < L)
    (hLip : LipschitzOnWith (NNReal.mk L hL.le) f (cube d)) :
    LipschitzOnWith (NNReal.mk L hL.le) (cutCone f L) (cube d) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.dist_eq, cutCone, cutCone]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ?_ ?_
  · rw [← Real.dist_eq]
    exact hLip.dist_le_mul u hu v hv
  · rw [← mul_sub, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) hL.le

theorem cutCone_nonneg (hL : 0 < L) (hδ : 0 < δ)
    (hf : ∀ x ∈ cube d, δ ≤ f x) (hx : x ∈ cube d) : 0 ≤ cutCone f L x :=
  le_min (hδ.le.trans (hf x hx)) (mul_nonneg hL.le (norm_nonneg _))

theorem cutCone_zero (hL : 0 < L) (hδ : 0 < δ) (hf : ∀ x ∈ cube d, δ ≤ f x) :
    cutCone f L 0 = 0 := by
  have h0 : (0:Point d) ∈ cube d := (origin d).property
  exact le_antisymm ((min_le_right _ _).trans_eq (by rw [norm_zero, mul_zero]))
    (cutCone_nonneg hL hδ hf h0)

theorem cutCone_outside (hL : 0 < L) (hδ : 0 < δ)
    (hLip : LipschitzOnWith (NNReal.mk L hL.le) f (cube d))
    (hp : ∀ x ∈ cube d, ‖x‖ ≤ δ/L → f x = δ)
    (hx : x ∈ cube d) (hr : δ/L ≤ ‖x‖) : cutCone f L x = f x := by
  let t := δ/L/‖x‖
  have hx0 := (div_pos hδ hL).trans_le hr
  have ht : 0 < t := div_pos (div_pos hδ hL) hx0
  have ht1 : t ≤ 1 := (div_le_one hx0).mpr hr
  have htx : t • x ∈ cube d := by
    apply mem_pi.mpr
    intro i _
    obtain ⟨hx₀,hx₁⟩ := cube_eval_mem_Icc hx i
    change t * x i ∈ Icc (0:ℝ) 1
    exact ⟨mul_nonneg ht.le hx₀, (mul_le_of_le_one_left hx₀ ht1).trans hx₁⟩
  have he : t * ‖x‖ = δ/L := div_mul_cancel₀ _ hx0.ne'
  have hnorm : ‖t • x‖ = δ/L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, he]
  have hdist : dist x (t • x) = ‖x‖ - δ/L := by
    rw [dist_eq_norm, show x - t • x = (1-t) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1), sub_mul, one_mul, he]
  have h := hLip.dist_le_mul x hx _ htx
  rw [Real.dist_eq, hp _ htx hnorm.le, hdist] at h
  change |f x - δ| ≤ L * (‖x‖ - δ/L) at h
  rw [mul_sub, mul_div_cancel₀ _ hL.ne'] at h
  exact min_eq_left (sub_le_sub_iff_right δ |>.mp ((le_abs_self _).trans h))

private theorem cutoff_ae {g : Point d → ℝ} {K : NNReal}
    (hg : LipschitzOnWith K g (cube d)) : AEMeasurable g (uniformCube d) := by
  rw [uniformCube_eq_volume_restrict]
  apply hg.continuousOn.aemeasurable
  rw [cube, pi_univ_Icc]
  exact measurableSet_Icc

theorem cutCone_map (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hLip : LipschitzOnWith (NNReal.mk L hL.le) f (cube d))
    (hf : ∀ x ∈ cube d, δ ≤ f x)
    (hp : ∀ x ∈ cube d, ‖x‖ ≤ δ/L → f x = δ) :
    (uniformCube d).map (cutCone f L) + ENNReal.ofReal ((δ/L)^d) • Measure.dirac δ =
      (uniformCube d).map f + rhoLaw d L δ := by
  have : IsFiniteMeasure (ENNReal.ofReal ((δ/L)^d) • Measure.dirac δ) := by
    constructor
    simp
  apply Measure.ext_of_Iic
  intro z
  have hmc := cutoff_ae (cutCone_lip hL hLip)
  have hmf := cutoff_ae hLip
  rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hmc measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hmf measurableSet_Iic]
  by_cases hz : δ ≤ z
  · have he : cutCone f L ⁻¹' Iic z =ᵐ[uniformCube d] f ⁻¹' Iic z := by
      filter_upwards [ae_cube d] with x hx
      apply propext
      change cutCone f L x ≤ z ↔ f x ≤ z
      rcases le_total ‖x‖ (δ/L) with hr|hr
      · exact ⟨fun _ => (hp x hx hr).trans_le hz, fun h => (min_le_left _ _).trans h⟩
      · rw [cutCone_outside hL hδ hLip hp hx hr]
    have hr := congrArg ENNReal.ofReal (rhoLaw_Iic_right hd hL hδ hz)
    rw [ofReal_measureReal] at hr
    rw [measure_congr he, indicator_of_mem (show δ ∈ Iic z from hz), Pi.one_apply,
      mul_one, hr]
  · have hz' := lt_of_not_ge hz
    have he : f ⁻¹' Iic z =ᵐ[uniformCube d] (∅ : Set (Point d)) := by
      filter_upwards [ae_cube d] with x hx
      exact propext ⟨fun h => (hz ((hf x hx).trans h)).elim, fun h => h.elim⟩
    have hc : cutCone f L ⁻¹' Iic z =ᵐ[uniformCube d] (fun x => L*‖x‖) ⁻¹' Iic z := by
      filter_upwards [ae_cube d] with x hx
      apply propext
      change min (f x) (L*‖x‖) ≤ z ↔ L*‖x‖ ≤ z
      rw [min_le_iff, or_iff_right (not_le_of_gt (hz'.trans_le (hf x hx)))]
    rw [measure_congr he, measure_empty, zero_add,
      indicator_of_notMem (show δ ∉ Iic z from hz), mul_zero, add_zero, measure_congr hc]
    by_cases hz0 : 0 ≤ z
    · have h := congrArg ENNReal.ofReal ((origin_cone_cdf d hL hz0 (hz'.le.trans hδL)).trans
        (rhoLaw_Iic hd hL hδ hz0 hz'.le).symm)
      have hm : Measurable (fun x : Point d => L*‖x‖) := measurable_const.mul measurable_norm
      rw [ofReal_measureReal, ofReal_measureReal, Measure.map_apply hm measurableSet_Iic] at h
      exact h
    · have hr := congrArg ENNReal.ofReal (rhoLaw_Iic_left d L δ (le_of_not_ge hz0))
      rw [ofReal_measureReal, ENNReal.ofReal_zero] at hr
      have hs : (fun x : Point d => L*‖x‖) ⁻¹' Iic z = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hz0 ((mul_nonneg hL.le (norm_nonneg x)).trans hx)
      rw [hs, measure_empty, hr]

end
end ConstrainedZeta.Hidden.Endpoint
