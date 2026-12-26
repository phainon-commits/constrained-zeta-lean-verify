import Analysis.EndpointExpansion
import Analysis.EndpointTest
import Analysis.EndpointLayer

/-! Volume II A4. A finite lower certificate from moments.
The endpoint bound also works with an arbitrary right endpoint B. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section
variable {k d : ℕ} {δ B L : ℝ}

/-- The positive series in A4 with upper endpoint B. -/
def series (k d : ℕ) (L δ B : ℝ) : ℝ :=
  (δ/L)^d / 2 * (1 + ∑ j ∈ range (k+1), coef k j / ((d+j).choose j : ℝ) *
      (δ / (B-δ))^j)

def J (k d : ℕ) (L δ : ℝ) := series k d L δ 1

def multiplier (k j : ℕ) (δ B : ℝ) := coef k j / (B-δ)^j

theorem twice_series (k d : ℕ) (L δ B : ℝ) :
    2 * series k d L δ B = (δ/L)^d + ∑ j ∈ range (k+1),
      multiplier k j δ B * ((δ/L)^d * δ^j / ((d+j).choose j : ℝ)) := by
  unfold series multiplier
  rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [div_pow]
  simp only [div_eq_mul_inv]
  ring

theorem twice_endpoint (hk : 0 < k) (hB : δ < B) (x : ℝ) :
    2 * endpoint k δ B x =
    1 + ∑ j ∈ range (k+1), multiplier k j δ B * (δ-x)^j := by
  have h : B-δ ≠ 0 := (sub_pos.mpr hB).ne'
  have hv : (B+δ-2*x)/(B-δ) = 1 + 2*((δ-x)/(B-δ)) := by field_simp; ring
  unfold endpoint
  rw [hv, cheb_expand hk, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [multiplier, div_pow]
  ring

theorem truncated_le (hk : 0 < k) (hB : δ < B) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) B) :
    kernel 0 δ x + (∑ j ∈ range (k+1), multiplier k j δ B * kernel j δ x)
      ≤ 2 * endpoint k δ B x := by
  by_cases ht : x ≤ δ
  · simp only [twice_endpoint hk hB, kernel, if_pos ht, pow_zero, le_refl]
  · have hn := endpoint_nonneg k hB hx
    simp only [kernel, if_neg ht, mul_zero, sum_const_zero, add_zero]
    exact mul_nonneg (by norm_num) hn

theorem series_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : UnitLaw μ f)
    (hk : 0 < k) (hL : 0 < L) (hδ : 0 ≤ δ) (hB : δ < B)
    (hmax : ∀ᵐ x ∂μ, f x ≤ B)
    (hvol : ∀ t : ℝ, 0 ≤ t → t ≤ δ → (t/L)^d ≤ μ.real {x | f x ≤ t}) :
    series k d L δ B ≤ ∫ x, endpoint k δ B (f x) ∂μ := by
  let g := hf.meas.mk f
  have hm : Measurable g := hf.meas.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[μ] g := hf.meas.ae_eq_mk
  have hn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hf.bounds, he] with x hx heq using heq ▸ hx.1
  have hv (t : ℝ) (ht : 0 ≤ t) (htδ : t ≤ δ) : (t/L)^d ≤ μ.real {x | g x ≤ t} := by
    refine (hvol t ht htδ).trans_eq (measureReal_congr ?_)
    filter_upwards [he] with x hx
    change (f x ≤ t) = (g x ≤ t)
    rw [hx]
  have hi := integrable_kernel μ hm hn hδ
  have hb := kernel_bound μ hm hn hL hδ hv
  have hi' : Integrable (fun x => endpoint k δ B (f x)) μ := by
    simpa only [eval_endpointPolynomial] using hf.integrable_eval (endpointPolynomial k δ B)
  have his (j : ℕ) (_ : j ∈ range (k+1)) :=
    (hi j).const_mul (multiplier k j δ B)
  have hcomp : (∫ x, kernel 0 δ (g x) +
      ∑ j ∈ range (k+1), multiplier k j δ B * kernel j δ (g x) ∂μ) ≤
      ∫ x, 2 * endpoint k δ B (f x) ∂μ := by
    apply integral_mono_ae ((hi 0).add (integrable_finsetSum _ his)) (hi'.const_mul _)
    filter_upwards [he, hf.bounds, hmax] with x hx hu ht
    rw [Pi.add_apply, ← hx]
    exact truncated_le hk hB ⟨hu.1,ht⟩
  rw [integral_add (hi 0) (integrable_finsetSum _ his), integral_finsetSum _ his,
    integral_const_mul] at hcomp
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  rw [twice_series]
  refine le_trans (add_le_add ?_ (sum_le_sum ?_)) hcomp
  · simpa using hb 0
  · intro j _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb j)
      (div_nonneg (coef_nonneg _ _) (pow_nonneg (sub_nonneg.mpr hB.le) _))

theorem Admissible.A4 {M : NNReal} {f : Point d → ℝ} (h : Admissible M f)
    (hδ : 0 < δ) (h1 : δ < 1) (hM : δ ≤ M) {r : ℕ} (hJ : 1 < J (2*r+1) d M δ) :
    rayleigh (uniformCube d) f r - δ < minimum f := by
  have hL : 0 < M := by exact_mod_cast hδ.trans_le hM
  by_contra! hr
  have hr' := h.law.endpoint_mean_le hδ h1 (le_sub_iff_add_le.mp hr)
  exact hJ.not_ge ((series_le_integral h.shift.law (Nat.succ_pos _) (hδ.trans_le hM)
    hδ.le h1 (h.shift.law.bounds.mono fun _ hx => hx.2)
    (fun _ ht hu => h.shift_tail hL ht (hu.trans hM))).trans hr')

theorem Admissible.positive_of_hankel {M : NNReal} {f : Point d → ℝ} (h : Admissible M f)
    (hδ : 0 < δ) (h1 : δ < 1) (hM : δ ≤ M) {r : ℕ} (hJ : 1 < J (2*r+1) d M δ)
    {a : ℝ} (ha : δ < a) (hpsd : hankelPSD (uniformCube d) f r a) :
    0 < minimum f := by
  have hr := (hankelPSD_iff_le_rayleigh h.law).mp hpsd
  exact lt_trans (sub_pos.mpr (ha.trans_le hr)) (h.A4 hδ h1 hM hJ)

end
end ConstrainedZeta.Hidden.Endpoint
