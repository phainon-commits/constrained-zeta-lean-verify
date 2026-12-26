import Analysis.UpperPenalty
import Analysis.UpperOrders
import Analysis.UpperProfile

/-! Volume II A §2.2. Limits of the endpoint allowance in both normalizations. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

variable {d : ℕ}

private theorem profile_gap_top (hd : 0 < d) (q : ℕ) (c : ℝ) :
    Tendsto (fun k => profile d q c k - d) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(profile_atTop hd q c).eventually_ge_atTop (a + d)] with k hk
  exact le_sub_iff_add_le.mpr hk

theorem allowance_limit (hd : 0 < d) (c L : ℝ) :
    Tendsto (fun k => allowance d L (profile d 0 c k) (edge k) 0 k)
      atTop (𝓝 (1-1/L^d)) := by
  have hg := profile_gap_top hd 0 c
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hg.atTop_div_const (show (0:ℝ) < 2 by norm_num)))
  have hc := ((tendsto_const_nhds (x := (d:ℝ))).div_atTop hg).mul_const (cap 0)
  have ha := (edge_limit.const_mul (d:ℝ)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [allowance, Function.comp_apply, zero_mul, mul_zero, add_zero] using
    ((((tendsto_const_nhds (x := 1-1/L^d)).add hc).add ha).add he)

private theorem gap_ratio (hd : 0 < d) (c : ℝ) :
    Tendsto (fun k : ℕ => log (k:ℝ) / (profile d 1 c k - d)) atTop (𝓝 (d:ℝ)⁻¹) := by
  have hl : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (profile_div_log d 1 c).sub ((tendsto_const_nhds (x := (d:ℝ))).div_atTop hl)
  rw [sub_zero] at hg
  simpa only [Pi.inv_apply, ← sub_div, inv_div] using hg.inv₀ (by positivity)

private theorem scaled_exp_limit (hd : 0 < d) (c : ℝ) :
    Tendsto (fun k : ℕ => log (k:ℝ) * exp (-((profile d 1 c k - d) / 2)))
      atTop (𝓝 0) := by
  have hg := profile_gap_top hd 1 c
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hg.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have h := ((gap_ratio hd c).const_mul 2).mul he
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hg.eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, pow_one]
  field_simp

theorem allowance_scaled_limit (hd : 0 < d) (c : ℝ) {b : ℕ → ℝ} {β : ℝ}
    (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun k : ℕ => log (k:ℝ) * allowance d 1 (profile d 1 c k) (edge k) (b k) k)
      atTop (𝓝 (cap β)) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hc := ((gap_ratio hd c).const_mul (d:ℝ)).mul (cap_continuous.continuousAt.tendsto.comp hb)
  have hs : Tendsto (fun k : ℕ => log (k:ℝ) / (k:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := ((hc.add ((log_edge_limit.const_mul (d:ℝ)).add hs)).add (scaled_exp_limit hd c))
  rw [mul_inv_cancel₀ hd', one_mul, mul_zero, add_zero, add_zero, add_zero] at h
  apply h.congr'
  filter_upwards with k
  simp only [allowance, Function.comp_apply, one_pow, div_one, sub_self, zero_add]
  ring

end
end ConstrainedZeta.Hidden.Endpoint
