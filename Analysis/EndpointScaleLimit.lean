import Analysis.EndpointScale

/-! Asymptotic endpoint integral in its intrinsic variables. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Topology Real
noncomputable section

theorem cutoff_limit {s : ℕ → ℕ} {r : ℕ → ℝ}
    (hr : ∀ᶠ i in atTop, 0 ≤ r i ∧ r i ≤ 1)
    (hs : Tendsto (fun i => (s i:ℝ) * r i) atTop (𝓝 0)) :
    Tendsto (fun i => (1-r i)^(s i)) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hs
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hr] with i hi
    have hh := one_add_mul_le_pow (a := -r i) (by linarith [hi.2] : (-2:ℝ) ≤ -r i) (s i)
    simpa only [mul_neg, ← sub_eq_add_neg] using hh
  · filter_upwards [hr] with i hi
    exact pow_le_one₀ (sub_nonneg.mpr hi.2) (sub_le_self _ hi.1)

theorem scaledIntegral_limit (d : ℕ) {n s : ℕ → ℕ} {δ B a u : ℕ → ℝ}
    (hb : ∀ᶠ i in atTop, 0 ≤ δ i ∧ δ i < B i ∧ a i = √(δ i/B i) ∧
      u i = (n i:ℝ)*a i)
    (ha : Tendsto a atTop (𝓝 0)) (hu : Tendsto u atTop atTop)
    (he : Tendsto (fun i => (n i:ℝ)*a i^2) atTop (𝓝 0))
    (hs : Tendsto (fun i => (s i:ℝ)*a i^2) atTop (𝓝 0)) :
    Tendsto (fun i => u i^(d+1) * scaledIntegral (n i) (s i) d (δ i) (B i) (u i))
      atTop (𝓝 (d.factorial:ℝ)) := by
  have hq : (fun i => a i^2) =ᶠ[atTop] (fun i => δ i/B i) := by
    filter_upwards [hb] with i hi
    rw [hi.2.2.1, sq_sqrt (div_nonneg hi.1 (hi.1.trans hi.2.1.le))]
  have hcut : Tendsto (fun i => (1-δ i/B i)^(s i)) atTop (𝓝 1) := by
    apply cutoff_limit
    · filter_upwards [hb] with i hi
      have hp := hi.1.trans_lt hi.2.1
      exact ⟨div_nonneg hi.1 hp.le, (div_le_one hp).mpr hi.2.1.le⟩
    · exact hs.congr' (by filter_upwards [hq] with i hi; exact congrArg ((s i:ℝ)*·) hi)
  have hlow := (hcut.mul ((Real.continuous_exp.tendsto _).comp (he.const_mul 2).neg)).mul ((tendsto_expMoment_corrected d).comp hu)
  have htail : Tendsto (fun i => u i^(d+1) * (3 * exp (-(2*u i)))) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d+1)).comp
      (hu.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have hz := ht.const_mul (3 / 2^(d+1))
    rw [mul_zero] at hz
    apply hz.congr'
    filter_upwards with i
    simp only [Function.comp_apply, mul_pow]
    field_simp
  have hhigh := (((Real.continuous_exp.tendsto _).comp (he.const_mul 6)).mul ((tendsto_expMoment d).comp hu)).add htail
  simp only [mul_zero, neg_zero, exp_zero, one_mul, add_zero] at hlow hhigh
  have huv := hu.eventually (eventually_gt_atTop 0)
  have hav := ha.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hb,huv,hav] with i hi hpos hsmall
    have h := (scaledIntegral_bounds (n i) (s i) d hi.1 hi.2.1 hi.2.2.1 hsmall.le hi.2.2.2).1
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hpos.le (d+1))
    simpa only [Function.comp_apply, mul_assoc, mul_left_comm, mul_comm] using h'
  · filter_upwards [hb,huv,hav] with i hi hpos hsmall
    have h := (scaledIntegral_bounds (n i) (s i) d hi.1 hi.2.1 hi.2.2.1 hsmall.le hi.2.2.2).2
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hpos.le (d+1))).trans_eq
    simp only [Function.comp_apply, mul_add, mul_assoc, mul_left_comm, mul_comm]

end
end ConstrainedZeta.Hidden.Endpoint
