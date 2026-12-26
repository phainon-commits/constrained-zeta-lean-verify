import Analysis.EndpointWeighted
import Analysis.EndpointFinite
import Analysis.EndpointCutoff

/-! The density version of (2), its finite evaluation at s = 0,
and the endpoint sandwich (4) for arbitrary finite orders. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section
variable {k d : ℕ} {δ B L : ℝ}

def model (k s d : ℕ) (L δ B : ℝ) :=
  ∫ x in (0:ℝ)..δ, endpoint k δ B x * (1-x/B)^s * density d L x

def term (j s d : ℕ) (L δ B : ℝ) :=
  ∫ x in (0:ℝ)..δ, (δ-x)^j * (1-x/B)^s * density d L x

theorem twice_model (hk : 0 < k) (hB : δ < B) (s d : ℕ) (L : ℝ) :
    2 * model k s d L δ B = term 0 s d L δ B +
      ∑ j ∈ range (k+1), multiplier k j δ B * term j s d L δ B := by
  let F (j : ℕ) (x : ℝ) := (δ-x)^j * (1-x/B)^s * density d L x
  have hi (j : ℕ) : IntervalIntegrable (F j) volume 0 δ :=
    intervalIntegrable_weighted_density d j s L δ B
  have hs (j : ℕ) (_ : j ∈ range (k+1)) := (hi j).const_mul (multiplier k j δ B)
  have his : IntervalIntegrable
      (fun x => ∑ j ∈ range (k+1), multiplier k j δ B * F j x) volume 0 δ := by
    apply Continuous.intervalIntegrable
    unfold F density
    fun_prop
  have hp (x : ℝ) : 2 * (endpoint k δ B x * (1-x/B)^s * density d L x) =
      F 0 x + ∑ j ∈ range (k+1), multiplier k j δ B * F j x := by
    rw [← mul_assoc, ← mul_assoc, twice_endpoint hk hB, add_mul, add_mul,
      Finset.sum_mul, Finset.sum_mul]
    unfold F
    simp only [pow_zero, one_mul, mul_assoc]
  unfold model
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hp]
  rw [intervalIntegral.integral_add (hi 0) his, intervalIntegral.integral_finsetSum hs]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

theorem model_eq_series (hk : 0 < k) (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < B) :
    model k 0 d L δ B = series k d L δ B := by
  have he (j : ℕ) : term j 0 d L δ B =
      (δ/L)^d * δ^j / ((d+j).choose j : ℝ) := by
    simpa only [term, density, pow_zero, mul_one] using beta_monomial hd hL hδ j
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [twice_model hk hB, twice_series]
  simp only [he, Nat.add_zero, Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, div_one]

theorem J_eq_model (hk : 0 < k) (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < 1) :
    J k d L δ = model k 0 d L δ 1 := (model_eq_series hk hd hL hδ hB).symm

theorem model_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : UnitLaw μ f)
    (hk : 0 < k) (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < B)
    (hmax : ∀ᵐ x ∂μ, f x ≤ B)
    (hvol : ∀ t : ℝ, 0 ≤ t → t ≤ δ → (t/L)^d ≤ μ.real {x | f x ≤ t}) (s : ℕ) :
    model k s d L δ B ≤ ∫ x, endpoint k δ B (f x) * (1 - f x / B)^s ∂μ := by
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
  have hb (j : ℕ) := weighted_bound μ hm hn hd hL hδ hB hv j s
  have hi' : Integrable (fun x => endpoint k δ B (f x) * (1 - f x / B)^s) μ := by
    open Polynomial in
      have heval (x : Ω) : endpoint k δ B (f x) * (1 - f x / B)^s =
          (endpointPolynomial k δ B * (1 - X * C B⁻¹)^s).eval (f x) := by
        rw [eval_mul, eval_pow, eval_sub, eval_one, eval_mul, eval_X, eval_C,
          eval_endpointPolynomial, div_eq_mul_inv]
      simp_rw [heval]
      exact hf.integrable_eval _
  have his (j : ℕ) (_ : j ∈ range (k+1)) :=
    (hb j).1.const_mul (multiplier k j δ B)
  have hc : (∫ x, weighted 0 s δ B (g x) +
        ∑ j ∈ range (k+1), multiplier k j δ B * weighted j s δ B (g x) ∂μ) ≤
        ∫ x, 2 * (endpoint k δ B (f x) * (1 - f x / B)^s) ∂μ := by
    apply integral_mono_ae ((hb 0).1.add (integrable_finsetSum _ his)) (hi'.const_mul _)
    filter_upwards [he, hf.bounds, hmax] with x hx hu ht
    rw [Pi.add_apply, ← hx]
    have hpow := pow_nonneg (sub_nonneg.mpr ((div_le_one (hδ.trans hB)).mpr ht)) s
    have hw := mul_le_mul_of_nonneg_right (truncated_le hk hB ⟨hu.1,ht⟩) hpow
    rw [add_mul, Finset.sum_mul] at hw
    simpa only [weighted, mul_assoc] using hw
  rw [integral_add (hb 0).1 (integrable_finsetSum _ his), integral_finsetSum _ his,
    integral_const_mul] at hc
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  rw [twice_model hk hB]
  refine le_trans (add_le_add (hb 0).2 (sum_le_sum ?_)) hc
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb j).2
    (div_nonneg (coef_nonneg _ _) (pow_nonneg (sub_nonneg.mpr hB.le) _))

theorem Admissible.endpoint_sandwich {M : NNReal} {f : Point d → ℝ} (h : Admissible M f)
    {x : Point d} (hx : x ∈ cube d) (hxB : f x - minimum f = B)
    (hmax : ∀ y ∈ cube d, f y - minimum f ≤ B)
    (hd : 0 < d) (hδ : 0 < δ) (hB : δ < B)
    {a : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) {m s : ℕ}
    (hr : minimum f + δ ≤ rayleigh (uniformCube d) f (m+s)) :
    model (2*m+1) (2*s) d M δ B ≤
      1 - ((B-a)/(M:ℝ))^d + Real.exp (-((2*s:ℕ):ℝ)*a/B) := by
  obtain ⟨z,hz,hz0,_⟩ := h.attained
  have hzero : minimum (fun x => f x - minimum f) = 0 := by
    obtain ⟨_,_,_,hm⟩ := h.shift.attained
    exact le_antisymm ((hm z hz).trans_eq (sub_eq_zero.mpr hz0)) h.shift.minimum_mem.1
  have hBM := h.shift.amplitude_le hzero hx hxB
  have hM : 0 < M := by exact_mod_cast (hδ.trans hB).trans_le hBM
  have hi := model_le_integral h.shift.law (Nat.succ_pos (2*m)) hd
    ((hδ.trans hB).trans_le hBM) hδ hB ((ae_cube d).mono hmax)
    (fun _ ht hu => h.shift_tail hM ht (hu.trans (hB.le.trans hBM))) (2*s)
  exact hi.trans ((h.law.endpoint_test hδ hB hr).trans
    (h.shift.cutoff_integral_le hM hx hxB hmax (hδ.trans hB) ha haB
      ((sub_le_self _ ha).trans hBM) (2*s)))

end
end ConstrainedZeta.Hidden.Endpoint
