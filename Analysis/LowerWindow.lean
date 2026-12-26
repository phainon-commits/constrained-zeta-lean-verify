import Analysis.LowerLimit

/-! Volume II A2 and A3, §2.3. Right endpoint, volume deficit and mass. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

def lowerB (v t : ℝ) := min (1-1/v) (1/t)

variable {d : ℕ} {L β ε y : ℝ} {M : ℕ → NNReal} {B : ℕ → ℝ}

theorem lowerB_scale {v t : ℝ} (hv : 0 < v) :
    v * (1 - lowerB v t) = max 1 (v * (1 - 1/t)) := by
  have he : v * (1 - (1 - 1/v)) = 1 := by rw [sub_sub_cancel]; field_simp
  unfold lowerB
  by_cases h : 1 - 1/v ≤ 1/t
  · rw [min_eq_left h,he,max_eq_left]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hv.le).trans_eq he
  · have ht := le_of_not_ge h
    rw [min_eq_right ht,max_eq_right]
    exact he.symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hv.le)

theorem A2_lowerB_scale (hd : 0 < d) (hp : 0 < L) (hL : L ≤ 1) (c : ℝ) :
    Tendsto (fun k => profile d 1 c k * (1-lowerB (profile d 1 c k) L)) atTop (𝓝 1) := by
  apply (tendsto_const_nhds (x := (1:ℝ))).congr'
  filter_upwards [(profile_atTop hd 1 c).eventually_gt_atTop 0] with k hk
  rw [lowerB_scale hk, max_eq_left]
  exact (mul_nonpos_of_nonneg_of_nonpos hk.le
    (sub_nonpos.mpr ((one_le_div hp).mpr hL))).trans zero_le_one

theorem A3_lowerB_scale (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) (c : ℝ) :
    Tendsto (fun k => profile d 1 c k * (1-lowerB (profile d 1 c k) (M k)))
      atTop (𝓝 (max 1 β)) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div (window_limit hd hw) one_ne_zero)
  have ht := (window_profile hd hw c).add (he.const_mul (d:ℝ))
  rw [div_one, sub_self, mul_zero, add_zero] at ht
  apply ((tendsto_const_nhds (x := (1:ℝ))).max ht).congr'
  filter_upwards [(profile_atTop hd 1 c).eventually_gt_atTop 0] with k hk
  rw [lowerB_scale hk]
  simp only [Pi.div_apply]
  congr 1
  ring

private theorem lower_pow_tendsto (hb : Tendsto B atTop (𝓝 1))
    (ht : Tendsto (fun k : ℕ => log (k:ℝ) * (1-B k)) atTop (𝓝 y)) (n : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ) * (1-B k^n)) atTop (𝓝 ((n:ℝ)*y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih.add ((hb.pow n).mul ht)
    rw [one_pow, one_mul] at hp
    rw [Nat.cast_succ, add_mul, one_mul]
    apply hp.congr'
    filter_upwards with k
    rw [pow_succ]
    ring

theorem lower_volume_limit (hd : 0 < d) {c : ℝ}
    (hy : Tendsto (fun k => profile d 1 c k * (1 - B k)) atTop (𝓝 y)) :
    Tendsto (fun k : ℕ => log (k:ℝ) * (1-B k^d)) atTop (𝓝 y) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv := profile_atTop hd 1 c
  have hb := lower_endpoint_limit hv hy
  have ht : Tendsto (fun k : ℕ => log (k:ℝ) * (1-B k)) atTop (𝓝 (y/d)) := by
    apply (hy.div (profile_div_log d 1 c) hd'.ne').congr'
    filter_upwards [hv.eventually_gt_atTop 0, eventually_gt_atTop 1] with k hk hk'
    have hl := log_pos (show 1 < (k:ℝ) by exact_mod_cast hk')
    simp only [Pi.div_apply]
    field_simp
  simpa only [mul_div_cancel₀ _ hd'.ne'] using lower_pow_tendsto hb ht d

theorem lower_window_mass (hd : 0 < d)
    (hy : Tendsto (fun k => profile d 1 (profileConstant d 1 (cap β) - ε) k * (1-B k))
       atTop (𝓝 (max 1 β))) :
    Tendsto (fun k : ℕ => log (k:ℝ) * model k 0 d 1
      ((profile d 1 (profileConstant d 1 (cap β) - ε) k / k)^2) (B k))
      atTop (𝓝 (max 1 β * exp (-2*ε))) := by
  have ht := lower_mass_limit hd zero_lt_one (cap_pos β) hy
  have he : cap β * exp (-2*ε) * exp (max 1 β) = max 1 β * exp (-2*ε) := by
    change max 1 β * exp (-max 1 β) * exp (-2*ε) * exp (max 1 β) = _
    rw [exp_neg (max 1 β)]
    field_simp
  simpa only [pow_one, he] using ht

theorem A2_mass (hd : 0 < d) (hp : 0 < L) (hL : L ≤ 1) (ε : ℝ) :
    Tendsto (fun k : ℕ =>
      let v := profile d 1 (profileConstant d 1 (cap 0) - ε) k
      log (k:ℝ) * model k 0 d 1 ((v/k)^2) (lowerB v L)) atTop (𝓝 (exp (-2*ε))) := by
  have ht := lower_window_mass (β:=0) (ε:=ε)
    (B:=fun k => lowerB (profile d 1 (profileConstant d 1 (cap 0) - ε) k) L) hd
    (by rw [max_eq_left zero_le_one]; exact A2_lowerB_scale hd hp hL _)
  simpa only [max_eq_left zero_le_one,one_mul] using ht

theorem A3_mass (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) (ε : ℝ) :
    Tendsto (fun k : ℕ =>
      let v := profile d 1 (profileConstant d 1 (cap β) - ε) k
      log (k:ℝ) * model k 0 d 1 ((v/k)^2) (lowerB v (M k)))
      atTop (𝓝 (max 1 β * exp (-2*ε))) :=
  lower_window_mass (β:=β) (ε:=ε)
    (B:=fun k => lowerB (profile d 1 (profileConstant d 1 (cap β) - ε) k) (M k))
    hd (A3_lowerB_scale hd hw _)

end
end ConstrainedZeta.Hidden.Endpoint
