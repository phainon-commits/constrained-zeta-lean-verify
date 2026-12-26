import Analysis.A5Necessary
import Analysis.A5Inverse

/-! Realize a baseline plus a finite sum of atoms by a Lipschitz map. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

variable {L a b δ r : ℝ} {ι : Type*} [Fintype ι] {v w : ι → ℝ}

def lineMoment (a b L : ℝ) (v w : ι → ℝ) (δ r : ℝ) (i : ℕ) :=
  (∫ x in a..b, x^i) / L + (∑ j, w j * v j ^ i) + r * δ^i

theorem lineMoment_zero (a b L : ℝ) (v w : ι → ℝ) (δ r : ℝ) :
    lineMoment a b L v w δ r 0 = (b-a)/L + ∑ j, w j + r := by
  simp [lineMoment]

theorem realize_lineMoment (hab : a ≤ b) (hL : 0 < L)
    (hv : ∀ j, v j ∈ Icc a b) (hw : ∀ j, 0 ≤ w j)
    (hd : δ ∈ Icc a b) (hr : 0 ≤ r)
    (hm : lineMoment a b L v w δ r 0 = 1) :
    ∃ f : ℝ → ℝ, LipschitzOnWith ⟨L,hL.le⟩ f (Icc 0 1) ∧
      f '' Icc 0 1 = Icc a b ∧ ∀ i : ℕ,
      (∫ x in (0:ℝ)..1, f x ^ i) = lineMoment a b L v w δ r i := by
  let atom (x t : ℝ) := ENNReal.ofReal t • Measure.dirac x
  let μ := baseLaw L a b + (∑ j, atom (v j) (w j)) + atom δ r
  have hpow (i : ℕ) : (∫ x, x^i ∂μ) = lineMoment a b L v w δ r i := by
    have hi (x t : ℝ) : Integrable (fun y => y^i) (atom x t) :=
      (integrable_dirac (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
    have hj (j : ι) (_ : j ∈ Finset.univ) := hi (v j) (w j)
    have hb : Integrable (fun y => y^i) (baseLaw L a b) :=
      by
        unfold baseLaw
        apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
        exact (show Continuous (fun y : ℝ => y^i) by fun_prop).integrableOn_Icc
    have he (x t : ℝ) (ht : 0 ≤ t) : (∫ y, y^i ∂atom x t) = t * x^i := by
      unfold atom
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ht, smul_eq_mul]
    unfold μ
    rw [integral_add_measure (hb.add_measure
        (integrable_finsetSum_measure.mpr hj)) (hi δ r),
      integral_add_measure hb (integrable_finsetSum_measure.mpr hj),
      integral_finsetSum_measure hj, he δ r hr, baseLaw_integral hL hab]
    simp_rw [show ∀ j, (∫ y, y^i ∂atom (v j) (w j)) = w j * v j^i from fun j => he _ _ (hw j)]
    rfl
  have hmass := (hpow 0).trans hm
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Measure.real] at hmass
  have : IsProbabilityMeasure μ := ⟨(ENNReal.toReal_eq_one_iff _).mp hmass⟩
  have hs : ∀ᵐ x ∂μ, x ∈ Icc a b := by
    have hat (x t : ℝ) (hx : x ∈ Icc a b) : ∀ᵐ y ∂atom x t, y ∈ Icc a b :=
      Measure.ae_smul_measure (by simpa using hx) _
    unfold μ
    rw [ae_add_measure_iff, ae_add_measure_iff, ae_finsetSum_measure_iff]
    exact ⟨⟨Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _, fun j _ => hat _ _ (hv j)⟩,
      hat _ _ hd⟩
  have hdle : ENNReal.ofReal (1/L) • volume.restrict (Icc a b) ≤ μ := by
    rw [one_div]
    exact Measure.le_add_right (Measure.le_add_right le_rfl)
  obtain ⟨f,hf,hf',he⟩ := exists_inverse_of_dominates hab hL hs hdle
  refine ⟨f,hf,hf',fun i => ?_⟩
  rw [← hpow i, ← he, integral_map (hf.continuousOn.aemeasurable (μ := volume) measurableSet_Icc)
    (show Continuous (fun x : ℝ => x^i) by fun_prop).aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

end
end ConstrainedZeta.Hidden.Endpoint
