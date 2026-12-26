import Analysis.UpperProfile
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Volume II A3. The critical window is preserved by the log profile
and the shift to the next order. -/

set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

variable {d : ℕ} {L : ℕ → NNReal} {β : ℝ}

private theorem log_nat_limit : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_nat_succ_sub :
    Tendsto (fun k : ℕ => log ((k+1:ℕ):ℝ) - log (k:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at h
  have ht := h.log one_ne_zero
  rw [log_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [← log_div (by positivity) hkp.ne']
  congr 1
  field_simp

variable (hd : 0 < d)
  (hw : Tendsto (fun k : ℕ => (d:ℝ) * log (k:ℝ) * ((L k:ℝ)-1)) atTop (𝓝 β))

include hd hw

theorem window_limit : Tendsto (fun k => (L k:ℝ)) atTop (𝓝 1) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht := (hw.mul (tendsto_inv_atTop_zero.comp
    (log_nat_limit.const_mul_atTop hd'))).add_const 1
  rw [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [log_nat_limit.eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply]
  field_simp
  exact sub_add_cancel _ _

theorem window_limit_nnreal : Tendsto L atTop (𝓝 1) :=
  NNReal.tendsto_coe.mp (by simpa only [NNReal.coe_one] using window_limit hd hw)

theorem window_pos : ∀ᶠ k in atTop, 0 < (L k:ℝ) :=
  (window_limit hd hw).eventually (lt_mem_nhds zero_lt_one)

theorem window_profile (c : ℝ) :
    Tendsto (fun k => (profile d 1 c k - d) * (1 - 1/(L k:ℝ))) atTop (𝓝 β) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr := ((profile_div_log d 1 c).sub
    ((tendsto_inv_atTop_zero.comp log_nat_limit).const_mul (d:ℝ))).div_const (d:ℝ)
  rw [mul_zero, sub_zero, div_self hd'.ne'] at hr
  have ht := (hr.mul hw).div (window_limit hd hw) one_ne_zero
  rw [one_mul, div_one] at ht
  apply ht.congr'
  filter_upwards [log_nat_limit.eventually_gt_atTop 0, window_pos hd hw] with k hk hL
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

theorem window_succ :
    Tendsto (fun k : ℕ => (d:ℝ) * log (k:ℝ) * ((L (k+1):ℝ)-1)) atTop (𝓝 β) := by
  have hs := tendsto_add_atTop_nat 1
  have ht := (hw.comp hs).sub ((log_nat_succ_sub.const_mul (d:ℝ)).mul
    (((window_limit hd hw).comp hs).sub_const 1))
  rw [mul_zero, zero_mul, sub_zero] at ht
  apply ht.congr'
  filter_upwards with k
  simp only [Function.comp_apply]
  ring

end
end ConstrainedZeta.Hidden.Endpoint
