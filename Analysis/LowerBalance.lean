import Analysis.LowerJoined
import Analysis.LowerTails

/-! Volume II A §2.4. Inserting the small cone removes precisely the extra
atom of the auxiliary law. The common parts cancel in all required moments. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

variable {k d : ℕ} {L δ a B η R : ℝ} {μ ν ρ : Measure ℝ}

theorem joinedLaw_replace (hR : 0 ≤ R) {s : ℝ} (hs : 0 ≤ s)
    (h : ν + reserveAtom δ s = joinedLaw μ d L δ a B η (R+s) + ρ) :
    ν = joinedLaw (ρ+μ) d L δ a B η R := by
  have ha : reserveAtom δ (R+s) = reserveAtom δ R + reserveAtom δ s := by
    rw [reserveAtom,reserveAtom,reserveAtom,ENNReal.ofReal_add hR hs,add_smul]
  have he : ν + reserveAtom δ s = joinedLaw (ρ+μ) d L δ a B η R + reserveAtom δ s := by
    rw [h,joinedLaw,joinedLaw,ha]
    ac_rfl
  apply Measure.ext
  intro t _
  have he' := congrArg (fun m : Measure ℝ => m t) he
  exact (ENNReal.add_left_inj (measure_ne_top (reserveAtom δ s) t)).mp he'

theorem joinedLaw_integral {i : ℕ} (hδ : δ ≤ a) (ha : a ≤ B)
    (hμ : Integrable (fun x : ℝ => x^i) μ) (d : ℕ) (L η R : ℝ) :
    (∫ x, x^i ∂joinedLaw μ d L δ a B η R) =
      (∫ x, x^i ∂μ) + (∫ x, x^i ∂fillLaw d L δ a B η) +
      ∫ x, x^i ∂reserveAtom δ R := by
  have hi : Integrable (fun x : ℝ => x^i) (fillLaw d L δ a B η) := by
    have ht : IntegrableOn (fun x : ℝ => x^i) (Icc δ B) (fillLaw d L δ a B η) :=
      (show Continuous (fun x : ℝ => x^i) by fun_prop).integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (fillLaw_support d L η hδ ha)] at ht
  have hr : Integrable (fun x : ℝ => x^i) (reserveAtom δ R) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [joinedLaw,integral_add_measure (hμ.add_measure hi) hr,integral_add_measure hμ hi]

theorem joinedLaw_moments (hk : 0 < k) (hδ : 0 ≤ δ) (hδa : δ ≤ a) (ha : a ≤ B)
    (hB : δ < B) (hL : 0 < L) (d : ℕ) (η R : ℝ) (i : ℕ) (hi : i ≤ k) :
    (∫ x, x^i ∂joinedLaw (rhoLaw d L δ + minusLaw k d L δ B) d L δ a B η R) =
    (∫ x, x^i ∂joinedLaw (plusLaw k d L δ B) d L δ a B η R) := by
  have hρ := rhoLaw_integrable d L δ (show Continuous (fun x : ℝ => x^i) by fun_prop)
  rw [joinedLaw_integral hδa ha (hρ.add_measure (atomicLaw_integrable _ _ _)),
    joinedLaw_integral hδa ha (atomicLaw_integrable _ _ _),
    lowerLaw_moments hk hδ hB hL d i hi]

end
end ConstrainedZeta.Hidden.Endpoint
