import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators
open Filter MeasureTheory

namespace ConstrainedZeta.Hidden

variable {X : Type*} [MeasurableSpace X]

/-- The line through the coefficient vector in coordinate i. -/
def shift (u : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℕ → ℝ :=
  fun j => u j + if j = i then t else 0

@[simp]
theorem shift_zero (u : ℕ → ℝ) (i : ℕ) : shift u i 0 = u := by
  funext j
  simp [shift]

/-- The denominator in the logarithm and its derivatives. -/
def denom (U : Finset ℕ) (w : ℕ → X → ℝ) (u : ℕ → ℝ) (x : X) : ℝ :=
  1 - ∑ j ∈ U, u j * w j x

noncomputable def logZ (μ : Measure X) (U : Finset ℕ) (w : ℕ → X → ℝ)
    (u : ℕ → ℝ) : ℝ :=
  -∫ x, Real.log (denom U w u x) ∂μ

noncomputable def Z (μ : Measure X) (U : Finset ℕ) (w : ℕ → X → ℝ)
    (u : ℕ → ℝ) : ℝ :=
  Real.exp (logZ μ U w u)

private noncomputable def kernelTerm (U : Finset ℕ) (w : ℕ → X → ℝ) (S : List ℕ)
    (u : ℕ → ℝ) (x : X) : ℝ :=
  (S.map (fun j => w j x)).prod / denom U w u x ^ S.length

/-- The integrated derivative kernel indexed by a list, with multiplicities. -/
noncomputable def zetaKernel (μ : Measure X) (U : Finset ℕ) (w : ℕ → X → ℝ)
    (S : List ℕ) (u : ℕ → ℝ) : ℝ :=
  (Nat.factorial (S.length - 1) : ℝ) *
    ∫ x, (S.map (fun j => w j x)).prod / denom U w u x ^ S.length ∂μ

variable (μ : Measure X) (U : Finset ℕ) (w : ℕ → X → ℝ)

omit [MeasurableSpace X] in
private theorem denom_shift (u : ℕ → ℝ) (i : ℕ) (hi : i ∈ U) (t : ℝ) (x : X) :
    denom U w (shift u i t) x = denom U w u x - t * w i x := by
  simp only [denom, shift, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', hi, if_true]
  ring

private theorem measurable_denom (hwM : ∀ j ∈ U, Measurable (w j)) (u : ℕ → ℝ) :
    Measurable (denom U w u) := by
  exact measurable_const.sub (Finset.measurable_sum _ fun j hj =>
    measurable_const.mul (hwM j hj))

private theorem measurable_prod (hwM : ∀ j ∈ U, Measurable (w j)) (S : List ℕ)
    (hS : ∀ j ∈ S, j ∈ U) :
    Measurable (fun x => (S.map (fun j => w j x)).prod) := by
  induction S with
  | nil => exact measurable_const
  | cons j S ih =>
    exact (hwM j (hS j (by simp))).mul (ih fun k hk => hS k (by simp [hk]))

private theorem measurable_kernelTerm (hwM : ∀ j ∈ U, Measurable (w j)) (S : List ℕ)
    (hS : ∀ j ∈ S, j ∈ U) (u : ℕ → ℝ) :
    Measurable (kernelTerm U w S u) :=
  (measurable_prod U w hwM S hS).div ((measurable_denom U w hwM u).pow_const _)

private theorem ae_weights (hwB : ∀ j ∈ U, ∀ᵐ x ∂μ, w j x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, ∀ j ∈ U, w j x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  exact fun j => (ae_all_iff.2 (hwB j))

omit [MeasurableSpace X] in
private theorem prod_bounds {x : X} (hx : ∀ j ∈ U, w j x ∈ Set.Icc (0 : ℝ) 1)
    (S : List ℕ) (hS : ∀ j ∈ S, j ∈ U) :
    (S.map (fun j => w j x)).prod ∈ Set.Icc (0 : ℝ) 1 := by
  induction S with
  | nil => simp
  | cons j S ih =>
    obtain ⟨hj₀, hj₁⟩ := hx j (hS j (by simp))
    obtain ⟨hS₀, hS₁⟩ := ih fun k hk => hS k (by simp [hk])
    exact ⟨mul_nonneg hj₀ hS₀, mul_le_one₀ hj₁ hS₀ hS₁⟩

omit [MeasurableSpace X] in
private theorem denom_bounds (u : ℕ → ℝ) {x : X}
    (hx : ∀ j ∈ U, w j x ∈ Set.Icc (0 : ℝ) 1) :
    denom U w u x ∈ Set.Icc (1 - ∑ j ∈ U, |u j|) (1 + ∑ j ∈ U, |u j|) := by
  have hsum : |∑ j ∈ U, u j * w j x| ≤ ∑ j ∈ U, |u j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_of_nonneg (hx j hj).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx j hj).2
  obtain ⟨hl, hr⟩ := abs_le.mp hsum
  exact ⟨by unfold denom; linarith, by unfold denom; linarith⟩

omit [MeasurableSpace X] in
private theorem denom_shift_lower (u : ℕ → ℝ) (i : ℕ) (hi : i ∈ U) {x : X}
    (hx : ∀ j ∈ U, w j x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) ((1 - ∑ j ∈ U, |u j|) / 2)) :
    (1 - ∑ j ∈ U, |u j|) / 2 ≤ denom U w (shift u i t) x := by
  have hterm : t * w i x ≤ |t| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (hx i hi).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx i hi).2)
  have ht' : |t| < (1 - ∑ j ∈ U, |u j|) / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hlow := (denom_bounds U w u hx).1
  rw [denom_shift U w u i hi]
  linarith

omit [MeasurableSpace X] in
private theorem hasDerivAt_denom_shift (u : ℕ → ℝ) (i : ℕ) (hi : i ∈ U) (x : X) (t : ℝ) :
    HasDerivAt (fun s => denom U w (shift u i s) x) (-w i x) t := by
  simp_rw [denom_shift U w u i hi]
  simpa [Pi.sub_apply] using! (hasDerivAt_const t (denom U w u x)).sub
    ((hasDerivAt_id t).mul_const (w i x))

private theorem norm_div_pow_le {v C d δ : ℝ} (hv : v ∈ Set.Icc 0 C)
    (hδ : 0 < δ) (hd : δ ≤ d) (n : ℕ) :
    ‖v / d ^ n‖ ≤ C / δ ^ n := by
  have hd₀ := hδ.trans_le hd
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hv.1 (pow_nonneg hd₀.le _))]
  exact ((div_le_div_iff_of_pos_right (pow_pos hd₀ _)).2 hv.2).trans
    (div_le_div_of_nonneg_left (hv.1.trans hv.2) (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hd _))

omit [MeasurableSpace X] in
private theorem hasDerivAt_neg_log_shift (u : ℕ → ℝ) (i : ℕ) (hi : i ∈ U) (x : X) (t : ℝ)
    (ht : denom U w (shift u i t) x ≠ 0) :
    HasDerivAt (fun s => -Real.log (denom U w (shift u i s) x))
      (kernelTerm U w [i] (shift u i t) x) t := by
  simpa [kernelTerm, neg_div, Pi.neg_apply] using! ((hasDerivAt_denom_shift U w u i hi x t).log ht).neg

/-- The logarithm's coordinate derivative is the singleton kernel. -/
theorem hasDerivAt_logZ_shift [IsProbabilityMeasure μ]
    (hwM : ∀ j ∈ U, Measurable (w j)) (hwB : ∀ j ∈ U, ∀ᵐ x ∂μ, w j x ∈ Set.Icc (0 : ℝ) 1)
    (u : ℕ → ℝ) (hu : ∑ j ∈ U, |u j| < 1) (i : ℕ) (hi : i ∈ U) :
    HasDerivAt (fun t => logZ μ U w (shift u i t)) (zetaKernel μ U w [i] u) 0 := by
  let δ : ℝ := (1 - ∑ j ∈ U, |u j|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let F : ℝ → X → ℝ := fun t x => -Real.log (denom U w (shift u i t) x)
  let G : ℝ → X → ℝ := fun t => kernelTerm U w [i] (shift u i t)
  have hiS : ∀ j ∈ [i], j ∈ U := by simpa
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (Real.measurable_log.comp (measurable_denom U w hwM _)).neg.aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    apply Integrable.of_bound (hF_meas 0) (max |Real.log (2 * δ)| |Real.log 2|)
    filter_upwards [ae_weights μ U w hwB] with x hx
    obtain ⟨hl, hr⟩ := denom_bounds U w u hx
    have hl' : 2 * δ ≤ denom U w u x := by dsimp [δ]; linarith
    have hr' : denom U w u x ≤ 2 := by linarith
    have hδ' : 0 < 2 * δ := by positivity
    have hlog₁ := Real.log_le_log hδ' hl'
    have hlog₂ := Real.log_le_log (hδ'.trans_le hl') hr'
    change ‖-Real.log (denom U w (shift u i 0) x)‖ ≤ _
    rw [shift_zero, norm_neg, Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by
      have := le_max_left |Real.log (2 * δ)| |Real.log 2|
      have := neg_abs_le (Real.log (2 * δ))
      linarith) hlog₁, hlog₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖G t x‖ ≤ 1 / δ := by
    filter_upwards [ae_weights μ U w hwB] with x hx t ht
    have hd := denom_shift_lower U w u i hi hx ht
    simpa [G, kernelTerm] using norm_div_pow_le (prod_bounds U w hx [i] hiS) hδ hd 1
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · x) (G t x) t := by
    filter_upwards [ae_weights μ U w hwB] with x hx t ht
    exact hasDerivAt_neg_log_shift U w u i hi x t
      (hδ.trans_le (denom_shift_lower U w u i hi hx ht)).ne'
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (bound := fun _ => 1 / δ) (Metric.ball_mem_nhds 0 hδ)
    (Eventually.of_forall hF_meas) hF_int
    ((measurable_kernelTerm U w hwM [i] hiS _).aestronglyMeasurable)
    h_bound (integrable_const _) h_diff).2
  simpa [F, G, kernelTerm, zetaKernel, logZ, integral_neg] using hd

omit [MeasurableSpace X] in
private theorem hasDerivAt_kernelTerm_shift (u : ℕ → ℝ) (i : ℕ) (hi : i ∈ U) (S : List ℕ)
    (hS : S ≠ []) (x : X) (t : ℝ) (ht : denom U w (shift u i t) x ≠ 0) :
    HasDerivAt (fun s => kernelTerm U w S (shift u i s) x)
      ((S.length : ℝ) * kernelTerm U w (i :: S) (shift u i t) x) t := by
  have h := (hasDerivAt_const t ((S.map (fun j => w j x)).prod)).fun_div
    ((hasDerivAt_denom_shift U w u i hi x t).fun_pow S.length) (pow_ne_zero _ ht)
  refine h.congr_deriv ?_
  simp only [kernelTerm, List.length_cons, List.map_cons, List.prod_cons, zero_mul, zero_sub]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hS : S.length ≠ 0)
  rw [hk, Nat.succ_sub_one]
  simp only [pow_succ]
  field_simp [ht]

/-- Differentiating a nonempty kernel prepends the coordinate to its index list. -/
theorem hasDerivAt_zetaKernel_shift [IsProbabilityMeasure μ]
    (hwM : ∀ j ∈ U, Measurable (w j)) (hwB : ∀ j ∈ U, ∀ᵐ x ∂μ, w j x ∈ Set.Icc (0 : ℝ) 1)
    (u : ℕ → ℝ) (hu : ∑ j ∈ U, |u j| < 1) (i : ℕ) (hi : i ∈ U) (S : List ℕ)
    (hne : S ≠ []) (hS : ∀ j ∈ S, j ∈ U) :
    HasDerivAt (fun t => zetaKernel μ U w S (shift u i t))
      (zetaKernel μ U w (i :: S) u) 0 := by
  let δ : ℝ := (1 - ∑ j ∈ U, |u j|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hzero : 0 ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  let F : ℝ → X → ℝ := fun t => kernelTerm U w S (shift u i t)
  let G : ℝ → X → ℝ := fun t x => (S.length : ℝ) * kernelTerm U w (i :: S) (shift u i t) x
  have hSi : ∀ j ∈ i :: S, j ∈ U := by
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hi
    · exact hS j hj
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (measurable_kernelTerm U w hwM S hS _).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable (G 0) μ :=
    (measurable_const.mul (measurable_kernelTerm U w hwM (i :: S) hSi _)).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    apply Integrable.of_bound (hF_meas 0) (1 / δ ^ S.length)
    filter_upwards [ae_weights μ U w hwB] with x hx
    exact norm_div_pow_le (prod_bounds U w hx S hS) hδ
      (denom_shift_lower U w u i hi hx hzero) _
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖G t x‖ ≤ (S.length : ℝ) * (1 / δ ^ (i :: S).length) := by
    filter_upwards [ae_weights μ U w hwB] with x hx t ht
    have hterm := norm_div_pow_le (prod_bounds U w hx (i :: S) hSi) hδ
      (denom_shift_lower U w u i hi hx ht) (i :: S).length
    simpa only [G, norm_mul, Real.norm_natCast, kernelTerm] using
      mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg S.length)
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · x) (G t x) t := by
    filter_upwards [ae_weights μ U w hwB] with x hx t ht
    exact hasDerivAt_kernelTerm_shift U w u i hi S hne x t
      (hδ.trans_le (denom_shift_lower U w u i hi hx ht)).ne'
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (bound := fun _ => (S.length : ℝ) * (1 / δ ^ (i :: S).length))
    (Metric.ball_mem_nhds 0 hδ) (Eventually.of_forall hF_meas) hF_int hG_meas
    h_bound (integrable_const _) h_diff).2.const_mul
    (Nat.factorial (S.length - 1) : ℝ)
  have hfact : (Nat.factorial (S.length - 1) : ℝ) * (S.length : ℝ) =
      (Nat.factorial S.length : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hne : S.length ≠ 0)
    rw [hk, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  simpa only [F, G, kernelTerm, zetaKernel, integral_const_mul, shift_zero,
    List.length_cons, Nat.succ_sub_one, ← mul_assoc, hfact] using hd

end ConstrainedZeta.Hidden



