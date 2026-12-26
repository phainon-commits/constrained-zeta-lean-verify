import Analysis.LowerWeights
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Volume II A §2.3. Realize the interpolation weights as finite Borel measures. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {k d : ℕ} {L δ B a b : ℝ} {v w : Fin (k+1) → ℝ}

def atomicLaw (v w : Fin (k+1) → ℝ) : Measure ℝ :=
  ∑ j, ENNReal.ofReal (w j) • Measure.dirac (v j)

theorem atomicLaw_integrable (v w : Fin (k+1) → ℝ) (f : ℝ → ℝ) :
    Integrable f (atomicLaw v w) := by
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

instance atomicLaw_finite (v w : Fin (k+1) → ℝ) : IsFiniteMeasure (atomicLaw v w) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    (atomicLaw_integrable v w (fun _ => 1))

theorem atomicLaw_integral (v : Fin (k+1) → ℝ) (hw : ∀ j, 0 ≤ w j) (f : ℝ → ℝ) :
    (∫ x, f x ∂atomicLaw v w) = ∑ j, w j * f (v j) := by
  have hi := atomicLaw_integrable v w f
  unfold atomicLaw at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]

theorem atomicLaw_mass (v : Fin (k+1) → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (atomicLaw v w).real univ = ∑ j, w j := by
  simpa only [integral_const, smul_eq_mul, mul_one] using atomicLaw_integral v hw (fun _ => 1)

theorem atomicLaw_real (v : Fin (k+1) → ℝ) (hw : ∀ j, 0 ≤ w j)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (atomicLaw v w).real s = ∑ j, if v j ∈ s then w j else 0 := by
  have h := atomicLaw_integral v hw (s.indicator (fun _ => 1))
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : v j ∈ s <;> simp [hj]

theorem atomicLaw_Ioi (v : Fin (k+1) → ℝ) (hw : ∀ j, 0 ≤ w j) (a : ℝ) :
    (atomicLaw v w).real (Ioi a) = ∑ j, if a < v j then w j else 0 := by
  classical
  rw [atomicLaw_real v hw measurableSet_Ioi]
  simp only [mem_Ioi]

theorem atomicLaw_support (hv : ∀ j, v j ∈ Icc a b) (w : Fin (k+1) → ℝ) :
    ∀ᵐ x ∂atomicLaw v w, x ∈ Icc a b := by
  rw [atomicLaw, ae_finsetSum_measure_iff]
  intro j _
  exact Measure.ae_smul_measure (by simpa using hv j) _

def rhoLaw (d : ℕ) (L δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) δ)).withDensity (fun x => ENNReal.ofReal (density d L x))

instance rhoLaw_finite (d : ℕ) (L δ : ℝ) : IsFiniteMeasure (rhoLaw d L δ) := by
  unfold rhoLaw
  apply isFiniteMeasure_withDensity_ofReal
  have h : Continuous (density d L) := by unfold density; fun_prop
  exact (h.integrableOn_Ioc (μ := volume) (a := 0) (b := δ)).hasFiniteIntegral

theorem rhoLaw_support (d : ℕ) (L δ : ℝ) : ∀ᵐ x ∂rhoLaw d L δ, x ∈ Icc (0:ℝ) δ := by
  unfold rhoLaw
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using Ioc_subset_Icc_self hx

theorem rhoLaw_integrable (d : ℕ) (L δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (rhoLaw d L δ) := by
  have hi : IntegrableOn f (Icc (0:ℝ) δ) (rhoLaw d L δ) := hf.integrableOn_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (rhoLaw_support d L δ)] at hi

theorem rhoLaw_integral (d : ℕ) (hL : 0 < L) (hδ : 0 ≤ δ) (f : ℝ → ℝ) :
    (∫ x, f x ∂rhoLaw d L δ) = ∫ x in (0:ℝ)..δ, density d L x * f x := by
  have h : Continuous (density d L) := by unfold density; fun_prop
  rw [rhoLaw, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hδ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by unfold density; positivity : 0 ≤ density d L x)]

theorem rhoLaw_moment (d : ℕ) (hL : 0 < L) (hδ : 0 ≤ δ) (i : ℕ) :
    (∫ x, x^i ∂rhoLaw d L δ) = ∫ x in (0:ℝ)..δ, density d L x * x^i :=
  rhoLaw_integral d hL hδ (fun x => x^i)

theorem rhoLaw_mass (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) :
    (rhoLaw d L δ).real univ = (δ/L)^d := by
  have h := rhoLaw_moment d hL hδ.le 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  simpa [density] using beta_monomial hd hL hδ 0

abbrev plusLaw (k d : ℕ) (L δ B : ℝ) :=
  atomicLaw (lobatto k δ B) (lowerPlus k d L δ B)

abbrev minusLaw (k d : ℕ) (L δ B : ℝ) :=
  atomicLaw (lobatto k δ B) (lowerMinus k d L δ B)

theorem plusLaw_support (hk : 0 < k) (hB : δ < B) (d : ℕ) (L : ℝ) :
    ∀ᵐ x ∂plusLaw k d L δ B, x ∈ Icc δ B :=
  atomicLaw_support (lobatto_mem hk hB) _

theorem minusLaw_support (hk : 0 < k) (hB : δ < B) (d : ℕ) (L : ℝ) :
    ∀ᵐ x ∂minusLaw k d L δ B, x ∈ Icc δ B :=
  atomicLaw_support (lobatto_mem hk hB) _

theorem plusLaw_mass (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L) (d : ℕ) :
    (plusLaw k d L δ B).real univ = model k 0 d L δ B := by
  rw [plusLaw, atomicLaw_mass _ (lowerPlus_nonneg hk hδ hB hL d), lowerPlus_mass hk hB]

theorem minusLaw_mass (hk : 0 < k) (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < B) :
    (minusLaw k d L δ B).real univ = model k 0 d L δ B - (δ/L)^d := by
  rw [minusLaw, atomicLaw_mass _ (lowerMinus_nonneg hk hδ.le hB hL d),
    lowerMinus_mass hk hd hL hδ hB]

theorem lowerLaw_mass (hk : 0 < k) (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < B) :
    (rhoLaw d L δ + minusLaw k d L δ B).real univ = (plusLaw k d L δ B).real univ := by
  rw [measureReal_add_apply, rhoLaw_mass hd hL hδ, minusLaw_mass hk hd hL hδ hB,
    plusLaw_mass hk hδ.le hB hL, add_sub_cancel]

/-- The two finite measures in §2.3 have equal moments through degree k. -/
theorem lowerLaw_moments (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (d i : ℕ) (hi : i ≤ k) :
    (∫ x, x^i ∂(rhoLaw d L δ + minusLaw k d L δ B)) =
      ∫ x, x^i ∂plusLaw k d L δ B := by
  have hr := rhoLaw_integrable d L δ (show Continuous (fun x : ℝ => x^i) by fun_prop)
  rw [minusLaw, plusLaw, integral_add_measure hr (atomicLaw_integrable _ _ _),
    atomicLaw_integral _ (lowerMinus_nonneg hk hδ hB hL d),
    atomicLaw_integral _ (lowerPlus_nonneg hk hδ hB hL d), rhoLaw_moment d hL hδ]
  exact lower_moments hk hB d L i hi

end
end ConstrainedZeta.Hidden.Endpoint
