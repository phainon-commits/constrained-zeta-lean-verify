import Analysis.EndpointLayer

/-! Volume II A §4. The grid example has the sharp exponent of the margin. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open Filter
open scoped Topology

/-- Mean violation from the uniform law on grid labels. -/
noncomputable def gridMargin (n d : ℕ) : ℝ := 1 / ((n : ℝ) * (n + 1 : ℝ) ^ d)

/-- The grid card and the reciprocal margin have matching exponents. -/
theorem grid_rate {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (gridMargin n d) ^ (-(d : ℝ) / (d + 1)) ≤ (n + 1 : ℝ) ^ d ∧
    (n + 1 : ℝ) ^ d ≤ (2 : ℝ) ^ d * (gridMargin n d) ^ (-(d : ℝ) / (d + 1)) := by
  let s : ℝ := (n : ℝ) + 1
  let α : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := by dsimp [s]; positivity
  have hden : 0 < (d : ℝ) + 1 := by positivity
  have hα₀ : 0 ≤ α := div_nonneg hd₀.le hden.le
  have hαd : α ≤ (d : ℝ) := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (d : ℝ)])
  have hαsum : α + (d : ℝ) * α = (d : ℝ) := by
    dsimp [α]
    field_simp
    ring
  have hsPow : s ^ d = s ^ α * s ^ ((d : ℝ) * α) := by
    rw [← Real.rpow_add hs, hαsum, Real.rpow_natCast]
  have heq : (gridMargin n d) ^ (-α) = ((n : ℝ) / s) ^ α * s ^ d := by
    have hm : gridMargin n d = ((n : ℝ) * s ^ d)⁻¹ := by simp [gridMargin, s, one_div]
    rw [hm, ← Real.rpow_neg_eq_inv_rpow, neg_neg,
      Real.mul_rpow hn₀.le (pow_nonneg hs.le _), ← Real.rpow_natCast_mul hs.le d α,
      Real.div_rpow hn₀.le hs.le α, hsPow, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs α).ne']
  have hlo : (1 : ℝ) / 2 ≤ (n : ℝ) / s :=
    (le_div_iff₀ hs).mpr (by dsimp [s]; linarith)
  have hhi : (n : ℝ) / s ≤ 1 := (div_le_iff₀ hs).mpr (by dsimp [s]; linarith)
  have hupper : (gridMargin n d) ^ (-α) ≤ s ^ d := by
    have hu : ((n : ℝ) / s) ^ α ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (div_nonneg hn₀.le hs.le) hhi hα₀
    rw [heq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (pow_nonneg hs.le d)
  have hlower : s ^ d ≤ (2 : ℝ) ^ d * (gridMargin n d) ^ (-α) := by
    have hconst : ((2 : ℝ) ^ d)⁻¹ ≤ ((n : ℝ) / s) ^ α := calc
      _ = (2 : ℝ) ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (-α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hαd)
      _ ≤ _ := by
        simpa only [Real.rpow_neg_eq_inv_rpow, one_div] using
          Real.rpow_le_rpow (by norm_num : 0 ≤ (1 : ℝ) / 2) hlo hα₀
    have ht : 1 ≤ ((n : ℝ) / s) ^ α * (2 : ℝ) ^ d :=
      (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ d)).mp (by simpa only [one_div] using hconst)
    calc
      s ^ d = 1 * s ^ d := (one_mul _).symm
      _ ≤ (((n : ℝ) / s) ^ α * (2 : ℝ) ^ d) * s ^ d :=
        mul_le_mul_of_nonneg_right ht (pow_nonneg hs.le _)
      _ = _ := by rw [heq]; ring
  simpa only [α, s, neg_div] using And.intro hupper hlower

theorem tendsto_gridMargin (d : ℕ) :
    Tendsto (fun n : ℕ => gridMargin n d) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * (n + 1 : ℝ) ^ d) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h : 1 ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have hinv := hden.inv_tendsto_atTop
  change Tendsto (fun n : ℕ => ((n : ℝ) * (n + 1 : ℝ) ^ d)⁻¹) atTop (𝓝 0) at hinv
  simpa only [gridMargin, one_div] using hinv

/-- Any smaller power of the reciprocal margin eventually underestimates the grid
card, even after multiplication by an arbitrary fixed positive constant. -/
theorem eventually_lt_grid_card {d : ℕ} {p C : ℝ} (hp : p < (d : ℝ) / (d + 1))
    (_hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (gridMargin n d) ^ (-p) < (n + 1 : ℝ) ^ d := by
  let α : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  have hgap : 0 < α - p := sub_pos.mpr hp
  have hpow : Tendsto (fun n => (gridMargin n d) ^ (α - p)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (α - p) (Or.inr hgap.le)).tendsto.comp
      (tendsto_gridMargin d)
    simpa only [Function.comp_def, Real.zero_rpow hgap.ne'] using h
  have hlim : Tendsto (fun n => C * (gridMargin n d) ^ (α - p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hpow
  have he : ∀ᶠ n : ℕ in atTop, C * (gridMargin n d) ^ (α - p) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℕ), he] with n hn he
  have hm : 0 < gridMargin n d := by unfold gridMargin; positivity
  calc
    C * (gridMargin n d) ^ (-p) = (C * (gridMargin n d) ^ (α - p)) * (gridMargin n d) ^ (-α) := by
      rw [mul_assoc, ← Real.rpow_add hm, show α - p + (-α) = -p by ring]
    _ < (gridMargin n d) ^ (-α) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hm (-α))
    _ ≤ _ := by
      by_cases hd : d = 0
      · subst d; simp [α]
      · simpa only [α, neg_div] using (grid_rate hn (Nat.pos_of_ne_zero hd)).1

end ConstrainedZeta.Hidden.Endpoint

