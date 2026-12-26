import Analysis.LowerAtoms

/-! Volume II A §2.4. The distribution of the truncated radial baseline. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section
variable {d : ℕ} {L δ z : ℝ}

private theorem rhoLaw_Iic_cut (d : ℕ) (L δ z : ℝ) :
    (rhoLaw d L δ).real (Iic z) = (rhoLaw d L (min δ z)).real univ := by
  rw [Measure.real, Measure.real, rhoLaw, rhoLaw,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem rhoLaw_Iic_left (d : ℕ) (L δ : ℝ) (hz : z ≤ 0) :
    (rhoLaw d L δ).real (Iic z) = 0 := by
  rw [rhoLaw_Iic_cut, Measure.real, rhoLaw, Ioc_eq_empty_of_le ((min_le_right δ z).trans hz)]
  simp

theorem rhoLaw_Iic (hd : 0 < d) (hL : 0 < L) (_hδ : 0 < δ) (hz : 0 ≤ z)
    (hzδ : z ≤ δ) : (rhoLaw d L δ).real (Iic z) = (z/L)^d := by
  rcases hz.eq_or_lt with h | h
  · rw [rhoLaw_Iic_left d L δ h.ge, ← h, zero_div, zero_pow hd.ne']
  rw [rhoLaw_Iic_cut, min_eq_right hzδ, rhoLaw_mass hd hL h]

theorem rhoLaw_Iic_right (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hz : δ ≤ z) :
    (rhoLaw d L δ).real (Iic z) = (δ/L)^d := by
  rw [rhoLaw_Iic_cut, min_eq_left hz, rhoLaw_mass hd hL hδ]

end
end ConstrainedZeta.Hidden.Endpoint
