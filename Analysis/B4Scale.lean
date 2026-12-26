import Analysis.ContinuousHidden

/-! Rounding the grid side and transferring the sample lower bound
to the logarithmic scale of the actual margin. All logs here are natural. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open Filter Real
noncomputable section

def gridCost (r : ℕ) : ℝ := 4*((2:ℝ)^r + 2)
def side (d p r m : ℕ) : ℕ := ⌈(2:ℝ)^r * (m:ℝ)^((p:ℝ)/d)⌉₊

variable {d p m : ℕ}

theorem side_spec (hd : 0 < d) (hm : 1 ≤ m) (p r : ℕ) :
    m^p * 2^r ≤ (side d p r m)^d ∧
    (gridCost r)⁻¹ * (m:ℝ)^(-((p:ℝ)/d)) ≤ rho (side d p r m) ∧
    rho (side d p r m) ≤ (m:ℝ)^(-((p:ℝ)/d)) := by
  let x : ℝ := (m:ℝ)^((p:ℝ)/d)
  let q := side d p r m
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ x := Real.one_le_rpow hm' (by positivity)
  have hc : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hl : 2^r * x ≤ (q:ℝ) := Nat.le_ceil _
  have hh : (q:ℝ) < 2^r * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpx : x ^ d = (m:ℝ)^p := by
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hd'.ne',Real.rpow_natCast]
  have hcap : (m:ℝ)^p * 2^r ≤ (q:ℝ)^d := by
    rw [← hpx,mul_comm]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl d)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc hd.ne') (by positivity)
  refine ⟨by exact_mod_cast hcap,?_⟩
  rw [Real.rpow_neg (by positivity)]
  change (gridCost r)⁻¹ * x⁻¹ ≤ 1 / (4 * ((q:ℝ) + 1)) ∧
    1 / (4 * ((q:ℝ) + 1)) ≤ x⁻¹
  rw [one_div, ← mul_inv]
  have hx0 : 0 < x := by linarith
  constructor
  · apply inv_anti₀ (by positivity)
    unfold gridCost
    nlinarith
  · apply inv_anti₀ hx0
    nlinarith

theorem rho_log_bounds (hd : 0 < d) (hm : 1 ≤ m) (hp : 1 ≤ p) (r : ℕ) :
    let h := rho (side d p r m)
    log m ≤ d * log (1/h) ∧
    (d:ℝ) * log (1/h) ≤ p * log m + d * log (gridCost r) := by
  let h := rho (side d p r m)
  have hh : 0 < h := rho_pos _
  have hc : 0 < gridCost r := by unfold gridCost; positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨_,hl,hu⟩ := side_spec hd hm p r
  have a := log_le_log hh hu
  have b := log_le_log (mul_pos (inv_pos.mpr hc) (rpow_pos_of_pos hm0 _)) hl
  rw [log_rpow hm0] at a
  rw [log_mul (inv_pos.mpr hc).ne' (rpow_pos_of_pos hm0 _).ne', log_inv, log_rpow hm0] at b
  change log m ≤ (d:ℝ) * log (1/h) ∧ (d:ℝ) * log (1/h) ≤ _
  rw [one_div,log_inv]
  have hq : (d:ℝ)*((p:ℝ)/d) = p := by field_simp
  have h1 := mul_le_mul_of_nonneg_left a hd0.le
  have h2 := mul_le_mul_of_nonneg_left b hd0.le
  have he : (d:ℝ) * (-((p:ℝ)/d) * log m) = -(p * log m) := by
    rw [neg_mul,mul_neg,← mul_assoc,hq]
  change -log (gridCost r) + -((p:ℝ)/d) * log m ≤ log h at b
  change (d:ℝ) * (-log (gridCost r) + -((p:ℝ)/d) * log m) ≤ d * log h at h2
  rw [mul_add,he] at h2
  have hmle := mul_le_mul_of_nonneg_right hp1 (log_nonneg hm1)
  constructor <;> linarith

theorem side_eventually (hd : 0 < d) (hp : 1 ≤ p) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, let h := rho (side d p r (2*b))
                       h < δ ∧ 1 ≤ log (log (1/h)) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have ht : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_gt_atTop ((d:ℝ)*log (1/δ))),
    ht.eventually (eventually_gt_atTop ((d:ℝ)*Real.exp 1))] with b hb h1 h2
  let h := rho (side d p r (2*b))
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hm := log_le_log hb0 (show (b:ℝ) ≤ ((2*b:ℕ):ℝ) by exact_mod_cast (by omega : b ≤ 2*b))
  have hl : log b ≤ d * log (1/h) :=
    hm.trans (rho_log_bounds hd (by omega : 1 ≤ 2*b) hp r).1
  have hh : 0 < h := rho_pos _
  have hx : exp 1 < log (1/h) := lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 hl) hd0.le
  constructor
  · have hl' : log (1/δ) < log (1/h) :=
      lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hl) hd0.le
    rw [one_div,one_div,log_inv,log_inv,neg_lt_neg_iff] at hl'
    exact (log_lt_log_iff hh hδ).mp hl'
  · simpa using log_le_log (exp_pos 1) hx.le

def loss (d r : ℕ) : ℝ :=
  (d * log (gridCost r) + 4 * log d) / log 2 + r + 4 / log 2

theorem loss_pos (hd : 0 < d) (r : ℕ) : 0 < loss d r := by
  have ha := log_nonneg (show 1 ≤ gridCost r by unfold gridCost; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) r])
  have hb := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have hc : 0 < log 2 := log_pos (by norm_num)
  unfold loss
  positivity

theorem transfer_lower (hd : 0 < d) (hp : 1 ≤ p) (hm : 2 ≤ m) (r n s : ℕ)
    (hs : n < s + r)
    (hn : (p:ℝ) * log m / log 2 - 4 * log (log m) / log 2 ≤ n)
    (he : 1 ≤ log (log (1/rho (side d p r m)))) :
    let h := rho (side d p r m)
    (d:ℝ) * log (1/h) / log 2 - loss d r * log (log (1/h)) ≤ s := by
  let h := rho (side d p r m)
  have hh : 0 < h := rho_pos _
  have hlt : h < 1 := rho_lt_one _
  have ht : 0 < log (1/h) := log_pos ((one_lt_div hh).mpr hlt)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < log m := log_pos (by exact_mod_cast hm)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨ha,hb⟩ := rho_log_bounds hd (show 1 ≤ m by omega) hp r
  have hz := log_le_log hm0 ha
  rw [log_mul hd0.ne' ht.ne'] at hz
  have hns : (n:ℝ) < s + (r:ℝ) := by exact_mod_cast hs
  let C := ((d:ℝ)*log (gridCost r) + 4 * log d) / log 2 + r
  have hC : 0 ≤ C := by
    have h3 := log_nonneg (show 1 ≤ gridCost r by unfold gridCost; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) r])
    have h4 := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    unfold C
    positivity
  have hv := mul_le_mul_of_nonneg_left he hC
  rw [mul_one] at hv
  change (d:ℝ)*log (1/h) / log 2 - (C + 4 / log 2) * log (log (1/h)) ≤ s
  have hq : (d:ℝ)*log (1/h) / log 2 ≤ (p*log (m:ℝ) + d*log (gridCost r)) / log 2 :=
    div_le_div_of_nonneg_right hb h2.le
  have hj := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4)) h2.le
  change C ≤ C * log (log (1/h)) at hv
  change log (log m) ≤ log d + log (log (1/h)) at hz
  change 4 * log (log m) / log 2 ≤ 4 * (log d + log (log (1/h))) / log 2 at hj
  unfold C at *
  simp only [div_eq_mul_inv] at hq hv hj hn ⊢
  linarith only [hq, hv, hj, hn, hns]

end
end ConstrainedZeta.Hidden
