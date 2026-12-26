import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Volume II A §2.3. Tail mass and the auxiliary scales for the lower construction. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

def lowerCut (k : ℕ) := 1 / √(k:ℝ)
def lowerGap (v : ℕ → ℝ) (k : ℕ) := (v k / (k:ℝ))^2
def lowerEta (d : ℕ) (v J : ℕ → ℝ) (k : ℕ) :=
  (2*((k:ℝ)+1)*lowerGap v k*J k/lowerCut k) ^ ((d:ℝ)⁻¹)

variable {d : ℕ} {v J : ℕ → ℝ}

theorem lowerEta_spec (hd : 0 < d) (v : ℕ → ℝ) {k : ℕ} (hj : 0 ≤ J k) :
    0 ≤ lowerEta d v J k ∧
    lowerEta d v J k ^ d = 2*((k:ℝ)+1)*lowerGap v k*J k/lowerCut k := by
  unfold lowerEta lowerGap lowerCut
  exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_inv_natCast_pow (by positivity) hd.ne'⟩

theorem lowerCut_scaled (p : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerCut k) atTop (𝓝 0) := by
  have hs := (isLittleO_log_rpow_rpow_atTop (p:ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, rpow_natCast, ← sqrt_eq_rpow, lowerCut, ← mul_div_assoc, mul_one] using hs

private theorem tail_factor (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (p : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p * ((k:ℝ)*lowerGap v k / lowerCut k)) atTop (𝓝 0) := by
  have ht := (hv.pow 2).mul (lowerCut_scaled (p+2))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hk1 : (1:ℝ) < k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hl := log_pos hk1
  have hs := sqrt_pos.mpr hk0
  simp only [lowerGap, lowerCut, pow_add]
  field_simp
  simp only [sq_sqrt hk0.le]

theorem lowerGap_scaled (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (p : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerGap v k) atTop (𝓝 0) := by
  have ha : Tendsto lowerCut atTop (𝓝 0) := by simpa using lowerCut_scaled 0
  have ht := (tail_factor hv p).mul (ha.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < lowerCut k := by unfold lowerCut; positivity
  field_simp

private theorem tail_scale (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (p : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p * (2*((k:ℝ)+1)*lowerGap v k/lowerCut k)) atTop (𝓝 0) := by
  have h := tail_factor hv p
  have ht := (h.add (h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul 2
  rw [zero_add, mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < lowerCut k := by unfold lowerCut; positivity
  field_simp

/-- The tail radius is negligible even after weighting by any fixed logarithmic power. -/
theorem lowerEta_scaled (hd : 0 < d)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (hj : ∀ᶠ k in atTop, J k ∈ Set.Icc (0:ℝ) 1) (p : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerEta d v J k) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => (log (k:ℝ)^p * lowerEta d v J k)^d) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tail_scale hv (p*d)) ?_ ?_
    · filter_upwards [hj, eventually_gt_atTop 1] with k hjk hk
      have he := (lowerEta_spec hd v hjk.1).1
      have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
      positivity
    · filter_upwards [hj, eventually_gt_atTop 1] with k hjk hk
      have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
      rw [mul_pow, (lowerEta_spec hd v hjk.1).2, pow_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by unfold lowerCut; positivity)
      exact mul_le_of_le_one_right (by unfold lowerGap; positivity) hjk.2
  have ht := hh.rpow_const_nhds_zero (p := (d:ℝ)⁻¹) (by positivity)
  apply ht.congr'
  filter_upwards [hj, eventually_gt_atTop 1] with k hjk hk
  have he := (lowerEta_spec hd v hjk.1).1
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
  exact Real.pow_rpow_inv_natCast (by positivity) hd.ne'


/-- The cut is eventually strictly above the positive left endpoint. -/
theorem lowerGap_cut (hd : 0 < d)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ))) :
    ∀ᶠ k in atTop, 0 < lowerGap v k ∧ lowerGap v k < lowerCut k := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)*lowerGap v k / lowerCut k) atTop (𝓝 0) := by
    simpa using tail_factor hv 0
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), hv.eventually (lt_mem_nhds hd'),
    eventually_gt_atTop 1] with k h₁ h₂ hk
  have hk1 : (1:ℝ) < k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans hk1
  have hl := log_pos hk1
  have hv0 := (div_pos_iff_of_pos_right hl).mp h₂
  have ha : 0 < lowerCut k := by unfold lowerCut; positivity
  have hg : 0 < lowerGap v k := by unfold lowerGap; positivity
  exact ⟨hg, (le_mul_of_one_le_left hg.le hk1.le).trans_lt ((div_lt_one ha).mp h₁)⟩

end
end ConstrainedZeta.Hidden.Endpoint
