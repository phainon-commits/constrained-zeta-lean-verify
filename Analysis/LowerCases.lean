import Analysis.LowerWindow
import Analysis.LowerReserve

/-! Volume II A §2.4. The three concrete lower constructions have enough
remaining mass for the common plateau at the left endpoint. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

def lowerJ (d : ℕ) (L : ℝ) (v B : ℕ → ℝ) (k : ℕ) :=
  model k 0 d L (lowerGap v k) (B k)

structure LowerCase (d p : ℕ) (L H ε : ℝ) (v B : ℕ → ℝ) : Prop where
  endpoint : Tendsto B atTop (𝓝 1)
  scale : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ))
  interval : ∀ᶠ k in atTop, 0 < lowerGap v k ∧ lowerGap v k < lowerCut k ∧
    lowerCut k < B k ∧ B k ≤ L
  mass : Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerJ d L v B k) atTop (𝓝 (H * exp (-2*ε)))
  mass_mem : ∀ᶠ k in atTop, lowerJ d L v B k ∈ Set.Icc (0:ℝ) 1
  reserve : Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerReserve d L v (lowerJ d L v B) B k)
    atTop (𝓝 (H * (1 - exp (-2*ε))))
  reserve_gt : ∀ᶠ k in atTop, d * lowerGap v k / L <
    lowerReserve d L v (lowerJ d L v B) B k
  reserve_div : Tendsto (fun k =>
    lowerReserve d L v (lowerJ d L v B) B k / lowerGap v k) atTop atTop

variable {d p : ℕ} {L H ε β : ℝ} {v B : ℕ → ℝ} {M : ℕ → NNReal}

theorem lower_case (hd : 0 < d) (hL : 0 < L) (hH : 0 < H) (hε : 0 < ε)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (hb : Tendsto B atTop (𝓝 1)) (hle : ∀ᶠ k in atTop, B k ≤ L)
    (hh : Tendsto (fun k : ℕ => log (k:ℝ)^p * (1 - (B k/L)^d)) atTop (𝓝 H))
    (hc : Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerJ d L v B k) atTop (𝓝 (H * exp (-2*ε)))) :
    LowerCase d p L H ε v B := by
  have hCH : H * exp (-2*ε) < H := mul_lt_of_lt_one_right hH
    (exp_lt_one_iff.mpr (by linarith))
  have hj : ∀ᶠ k in atTop, lowerJ d L v B k ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hc.eventually_lt hh hCH,
      hc.eventually (lt_mem_nhds (mul_pos hH (exp_pos _))),
      hb.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 1] with k hu hl hb' hk
    have hp := pow_pos (log_pos (show 1 < (k:ℝ) by exact_mod_cast hk)) p
    exact ⟨((pos_of_mul_pos_right hl hp.le)).le,
      ((mul_lt_mul_iff_right₀ hp).mp hu).le.trans (sub_le_self _ (by positivity))⟩
  have hr := lowerReserve_limit hd hv hj hb hh hc
  refine ⟨hb, hv, ?_, hc, hj, ?_, lowerReserve_eventually hd hv hj hb hh hc hCH, ?_⟩
  · have ha : Tendsto lowerCut atTop (𝓝 0) := by simpa using lowerCut_scaled 0
    filter_upwards [lowerGap_cut hd hv, ha.eventually_lt hb zero_lt_one, hle] with k hk ha' hle'
    exact ⟨hk.1,hk.2,ha',hle'⟩
  · rwa [mul_sub, mul_one]
  · exact lowerReserve_ratio hd hv hr (sub_pos.mpr hCH)

theorem A1_case (hd : 0 < d) (hL : 1 < L) (hε : 0 < ε) :
    LowerCase d 0 L (1-1/L^d) ε (profile d 0 (profileConstant d L (1-1/L^d) - ε))
      (fun _ => 1) := by
  have hl := one_lt_pow₀ hL hd.ne'
  have hH : 0 < 1-1/L^d := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hl)).mpr hl)
  refine lower_case hd (zero_lt_one.trans hL) hH hε (profile_div_log _ _ _)
    tendsto_const_nhds (Eventually.of_forall fun _ => hL.le) ?_ ?_
  · simp only [pow_zero, one_mul, div_pow, one_pow]
    exact tendsto_const_nhds
  · simp only [pow_zero, one_mul]
    exact A1_mass hd hL ε

theorem lower_scaled_case {c : ℝ} {t : ℕ → ℝ}
    (hd : 0 < d) (hH : 0 < H) (hε : 0 < ε)
    (hy : Tendsto (fun k => profile d 1 c k * (1 - lowerB (profile d 1 c k) (t k)))
      atTop (𝓝 H))
    (hc : Tendsto (fun k : ℕ => log (k:ℝ) * model k 0 d 1
      ((profile d 1 c k / k)^2) (lowerB (profile d 1 c k) (t k)))
      atTop (𝓝 (H * exp (-2*ε)))) :
    LowerCase d 1 1 H ε (profile d 1 c) (fun k => lowerB (profile d 1 c k) (t k)) := by
  let B' := fun k => lowerB (profile d 1 c k) (t k)
  have hv := profile_atTop hd 1 c
  refine lower_case hd zero_lt_one hH hε (profile_div_log _ _ _)
    (lower_endpoint_limit (B:=B') hv hy) ?_ ?_ ?_
  · filter_upwards [hv.eventually_gt_atTop 0] with k hk
    exact (min_le_left _ _).trans (sub_le_self _ (by positivity))
  · simp only [pow_one, div_one]
    exact lower_volume_limit (B:=B') hd hy
  · simp only [pow_one]
    exact hc

theorem A2_case (hd : 0 < d) (hp : 0 < L) (hL : L ≤ 1) (hε : 0 < ε) :
    let v := profile d 1 (profileConstant d 1 (cap 0) - ε)
    LowerCase d 1 1 1 ε v (fun k => lowerB (v k) L) := by
  refine lower_scaled_case (t := fun _ => L) hd zero_lt_one hε (A2_lowerB_scale hd hp hL _) ?_
  rw [one_mul]
  exact A2_mass hd hp hL ε

theorem A3_case (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) (hε : 0 < ε) :
    let v := profile d 1 (profileConstant d 1 (cap β) - ε)
    LowerCase d 1 1 (max 1 β) ε v (fun k => lowerB (v k) (M k)) :=
  lower_scaled_case (t:=fun k => (M k:ℝ)) hd (zero_lt_one.trans_le (le_max_left _ _))
    hε (A3_lowerB_scale hd hw _) (A3_mass hd hw ε)

end
end ConstrainedZeta.Hidden.Endpoint
