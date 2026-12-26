import Analysis.LowerFill
import Analysis.LowerGrowth

/-! The common connecting density and a reserve atom give a probability law
whose upper tail satisfies the inverse Lipschitz condition. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section
variable {d : ℕ} {δ a B η R L : ℝ}

def reserveAtom (δ R : ℝ) : Measure ℝ := ENNReal.ofReal R • Measure.dirac δ

instance reserveAtom_finite (δ R : ℝ) : IsFiniteMeasure (reserveAtom δ R) := by
  constructor
  simp [reserveAtom,Measure.smul_apply]

def joinedLaw (μ : Measure ℝ) (d : ℕ) (L δ a B η R : ℝ) :=
  μ + fillLaw d L δ a B η + reserveAtom δ R

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

instance joinedLaw_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℕ) (L δ a B η R : ℝ) :
    IsFiniteMeasure (joinedLaw μ d L δ a B η R) := by unfold joinedLaw; infer_instance

theorem joinedLaw_prob (hL : 0 < L) (hδ : δ ≤ a) (ha : a ≤ B) (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hm : μ.real univ + fillMass d L δ a B η + R = 1) :
    IsProbabilityMeasure (joinedLaw μ d L δ a B η R) := by
  have he : (reserveAtom δ R).real univ = R := by
    simp [reserveAtom,measureReal_def,ENNReal.toReal_ofReal hR]
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  change (joinedLaw μ d L δ a B η R).real univ = 1
  rw [joinedLaw,measureReal_add_apply,measureReal_add_apply,he,fillLaw_mass d hL hδ ha hη,hm]

omit [IsFiniteMeasure μ] in
theorem joinedLaw_support (hδ : δ ≤ a) (ha : a ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B)
    (d : ℕ) (L η R : ℝ) : ∀ᵐ x ∂joinedLaw μ d L δ a B η R, x ∈ Icc δ B := by
  rw [joinedLaw,ae_add_measure_iff,ae_add_measure_iff]
  refine ⟨⟨hs,fillLaw_support d L η hδ ha⟩,?_⟩
  exact Measure.ae_smul_measure (by simpa using hδ.trans ha) _

theorem joinedLaw_plateau (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℕ) (L δ a B η : ℝ)
    (hR : 0 ≤ R) : R ≤ (joinedLaw μ d L δ a B η R).real (Iic δ) := by
  have he : (reserveAtom δ R).real (Iic δ) = R := by
    simp [reserveAtom,measureReal_def,ENNReal.toReal_ofReal hR]
  rw [joinedLaw,measureReal_add_apply,he]
  exact le_add_of_nonneg_left measureReal_nonneg

theorem joinedLaw_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℕ) (L a B η R : ℝ)
    {x : ℝ} (hx : δ ≤ x) :
    (joinedLaw μ d L δ a B η R).real (Ioi x) =
      μ.real (Ioi x) + (fillLaw d L δ a B η).real (Ioi x) := by
  have he : (reserveAtom δ R).real (Ioi x) = 0 := by
    simp [reserveAtom,measureReal_def,not_lt.mpr hx]
  rw [joinedLaw,measureReal_add_apply,measureReal_add_apply,he,add_zero]

theorem joinedLaw_slope (hd : 0 < d) (hL : 0 < L) (hδ : δ ≤ a) (_ha : a ≤ B)
    (hη : 0 ≤ η) (ht : μ.real (Ici a) ≤ η^d)
    [IsProbabilityMeasure (joinedLaw μ d L δ a B η R)] :
    ∀ x y : ℝ, δ ≤ x → x < y → y ≤ B →
      tailRoot (joinedLaw μ d L δ a B η R) d y + (y-x)/L ≤
      tailRoot (joinedLaw μ d L δ a B η R) d x := by
  let ν := joinedLaw μ d L δ a B η R
  have near (x y : ℝ) (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
      tailRoot ν d y + (y-x)/L ≤ tailRoot ν d x := by
    apply tailRoot_near ν hd hxy
    unfold ν
    rw [joinedLaw_tail _ _ _ _ _ _ _ (hx.trans hxy),joinedLaw_tail _ _ _ _ _ _ _ hx,
      fillLaw_near d hL hx hxy hy]
    linarith only [measureReal_mono (μ:=μ) (Ioi_subset_Ioi hxy), mul_div_assoc (d:ℝ) (y-x) L]
  have far (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ B) :
      tailRoot ν d y + (y-x)/L ≤ tailRoot ν d x := by
    have hya := hx.trans hxy
    apply tailRoot_far ν hd (add_nonneg (div_nonneg (sub_nonneg.mpr hy) hL.le) hη)
      (div_nonneg (sub_nonneg.mpr hxy) hL.le)
    · unfold ν
      rw [joinedLaw_tail _ _ _ _ _ _ _ (hδ.trans hya),fillLaw_far d hL hη hya hy]
      have he := (measureReal_mono (μ:=μ) (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hya))).trans ht
      linarith
    · unfold ν
      rw [joinedLaw_tail _ _ _ _ _ _ _ (hδ.trans hya), joinedLaw_tail _ _ _ _ _ _ _ (hδ.trans hx),
        fillLaw_far d hL hη hya hy,fillLaw_far d hL hη hx (hxy.trans hy),
        show (B-y)/L+η+(y-x)/L=(B-x)/L+η by ring]
      linarith only [measureReal_mono (μ:=μ) (Ioi_subset_Ioi hxy)]
  intro x y hx hxy hy
  rcases le_total y a with h|h
  · exact near x y hx hxy.le h
  rcases le_total a x with h'|h'
  · exact far x y h' hxy.le hy
  change tailRoot ν d y + (y-x)/L ≤ tailRoot ν d x
  rw [show (y-x)/L = (y-a)/L + (a-x)/L by ring, ← add_assoc]
  exact (add_le_add_left (far a y le_rfl h hy) _).trans (near x a hx h' le_rfl)

end
end ConstrainedZeta.Hidden.Endpoint
