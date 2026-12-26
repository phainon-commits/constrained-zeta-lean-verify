import Analysis.EndpointOrders

/-! Volume II A §2.1, formula (3). -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section
variable {n s : ℕ → ℕ} {B L v : ℕ → ℝ} {b M c D C : ℝ}

theorem log_over_sqrt :
    Tendsto (fun i : ℕ => log (i:ℝ) / √(i:ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem log_scale_bounds (hb : 0 < b) (hc : 0 < c)
    (hv : ∀ᶠ i in atTop, b ≤ B i ∧ B i ≤ M ∧
      c*log (i:ℝ) ≤ v i ∧ v i ≤ D*log (i:ℝ)) :
    Tendsto (fun i : ℕ => √(i:ℝ) * (v i / i / √(B i))) atTop (𝓝 0) ∧
    Tendsto (fun i : ℕ => (i:ℝ) * (v i / i / √(B i))) atTop atTop := by
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ i in atTop, 0 < v i ∧ 0 < B i ∧ 0 < i := by
    filter_upwards [hv,ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with i hi h hi0
    exact ⟨(mul_pos hc h).trans_le hi.2.2.1,hb.trans_le hi.1,hi0⟩
  constructor
  · have hz := log_over_sqrt.const_mul (D/√b)
    rw [mul_zero] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · filter_upwards [hp] with i hi
      obtain ⟨h1,h2,h3⟩ := hi
      positivity
    filter_upwards [hp,hv] with i h hi
    obtain ⟨h1,h2,h3⟩ := h
    calc
      _ = (v i / √(B i))/√(i:ℝ) := by field_simp; rw [sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ (D * log i / √b)/√(i:ℝ) := by
        apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        exact div_le_div₀ (h1.le.trans hi.2.2.2) hi.2.2.2 (sqrt_pos.mpr hb) (sqrt_le_sqrt hi.1)
      _ = _ := by ring
  · obtain ⟨_,hi⟩ := hv.exists
    have hM := (hb.trans_le hi.1).trans_le hi.2.1
    refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop (div_pos hc (sqrt_pos.mpr hM)))
    filter_upwards [hp,hv] with i h hi'
    obtain ⟨h1,h2,h3⟩ := h
    calc
      _ = c * log i / √M := by ring
      _ ≤ v i / √(B i) := div_le_div₀ h1.le hi'.2.2.1 (sqrt_pos.mpr h2) (sqrt_le_sqrt hi'.2.1)
      _ = _ := by field_simp

/-- Original log regime, also allowing L to vary over all positive values.
The ratio tends to one, even for a nonconvergent sequence B in [b,M]. -/
theorem endpoint_asymptotic {d : ℕ} (hd : 0 < d)
    (hb : 0 < b) (hc : 0 < c)
    (hv : ∀ᶠ i in atTop, b ≤ B i ∧ B i ≤ M ∧
      c*log (i:ℝ) ≤ v i ∧ v i ≤ D*log (i:ℝ))
    (hL : ∀ᶠ i in atTop, 0 < L i)
    (ho : ∀ᶠ i in atTop, |(n i:ℝ)-i| ≤ C * √(i:ℝ) ∧ (s i:ℝ) ≤ C * √(i:ℝ)) :
    Tendsto (fun i => model (n i) (s i) d (L i) ((v i/i)^2) (B i) /
      ((d.factorial:ℝ)/(4*L i^d) * (√(B i*(v i/i)^2)/i)^d * exp (2*v i/√(B i))))
      atTop (𝓝 1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨ht,hw⟩ := log_scale_bounds hb hc hv
  let a (i : ℕ) := v i / i / √(B i)
  let δ (i : ℕ) := (v i/i)^2
  have hh : ∀ᶠ i in atTop, 0 < δ i ∧ δ i < B i ∧ 0 < L i ∧ a i = √(δ i/B i) := by
    filter_upwards [hv,hL,eventually_gt_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)]
      with i hi hiL hi1 hi2
    have hi' : (1:ℝ) < i := by exact_mod_cast hi1
    have hi0 : (0:ℝ) < i := zero_lt_one.trans hi'
    have hv' := (mul_pos hc (log_pos hi')).trans_le hi.2.2.1
    have hp := hb.trans_le hi.1
    have hδ : 0 < δ i := by unfold δ; positivity
    have he : a i = √(δ i/B i) := by
      unfold a δ
      rw [sqrt_div (sq_nonneg _), sqrt_sq (by positivity)]
    refine ⟨hδ,?_,hiL,he⟩
    have hle : a i < 1 := lt_of_le_of_lt (le_mul_of_one_le_left
      (by unfold a; positivity) (Real.one_le_sqrt.mpr hi'.le)) hi2
    rw [he] at hle
    apply (div_lt_one hp).mp
    nlinarith [sqrt_nonneg (δ i/B i), sq_sqrt (div_nonneg hδ.le hp.le)]
  apply (model_ratio_scaled d hh ht hw ho).congr'
  filter_upwards [hh,eventually_gt_atTop 0] with i hi hi0
  have hx : (0:ℝ) < i := by exact_mod_cast hi0
  have he : (2:ℝ)*i*√(δ i/B i) = 2*v i/√(B i) := by
    rw [← hi.2.2.2]
    unfold a
    field_simp
  rw [principal,he]

end
end ConstrainedZeta.Hidden.Endpoint
