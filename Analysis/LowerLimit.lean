import Analysis.UpperWidth
import Analysis.UpperWindow

/-! Volume II A §2.3. Interpolation mass for a moving right endpoint.
The endpoint displacement contributes a factor exp y to the limit. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

variable {d q : ℕ} {L H ε y : ℝ} {B v : ℕ → ℝ}

theorem lower_endpoint_limit (hv : Tendsto v atTop atTop)
    (hy : Tendsto (fun k => v k * (1 - B k)) atTop (𝓝 y)) :
    Tendsto B atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    (hy.mul (tendsto_inv_atTop_zero.comp hv))
  rw [mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [hv.eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply]
  field_simp
  ring

theorem lower_phase_limit (hb : Tendsto B atTop (𝓝 1))
    (hy : Tendsto (fun k => v k * (1 - B k)) atTop (𝓝 y)) :
    Tendsto (fun k => 2 * v k / √(B k) - 2 * v k) atTop (𝓝 y) := by
  have hs := hb.sqrt
  rw [sqrt_one] at hs
  have ht := (hy.const_mul 2).div (hs.mul (hs.const_add 1)) (by norm_num)
  rw [show 2*y/(1*(1+1)) = y by ring] at ht
  apply ht.congr'
  filter_upwards [hb.eventually (lt_mem_nhds zero_lt_one)] with k hk
  simp only [Pi.div_apply]
  field_simp
  nlinarith [congrArg (fun z => v k * z) (sq_sqrt hk.le)]

theorem lower_mass_limit (hd : 0 < d) (hL : 0 < L) (hH : 0 < H)
    (hy : Tendsto (fun k => profile d q (profileConstant d L H - ε) k * (1 - B k))
      atTop (𝓝 y)) :
    Tendsto (fun k : ℕ => log (k:ℝ)^q * model k 0 d L
      ((profile d q (profileConstant d L H - ε) k / k)^2) (B k))
      atTop (𝓝 (H * exp (-2*ε) * exp y)) := by
  let c := profileConstant d L H - ε
  let w := profile d q c
  have hw : Tendsto w atTop atTop := profile_atTop hd q c
  have hb := lower_endpoint_limit hw hy
  have hr : Tendsto (fun k => model k 0 d L ((w k / k)^2) (B k) /
      predicted d k L (w k) (B k)) atTop (𝓝 1) := by
    refine endpoint_asymptotic (n := fun k => k) (s := fun _ => 0)
      (C := 1) (v := w) (B := B) (b := 1/2) (M := 2) (c := d/2)
      (D := 2*(d:ℝ)) (L := fun _ => L) hd (by norm_num) (by positivity) ?_
      (Eventually.of_forall fun _ => hL) ?_
    · filter_upwards [profile_bounds hd q c,
        hb.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
        hb.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
        with k hv h₁ h₂ using ⟨h₁.le,h₂.le,hv⟩
    · filter_upwards with i
      simp only [sub_self, abs_zero, Nat.cast_zero, one_mul]
      exact ⟨sqrt_nonneg _, sqrt_nonneg _⟩
  have hc : Tendsto (fun k : ℕ => log (k:ℝ)^q * center d L (w k) k)
      atTop (𝓝 (H * exp (-2*ε))) := by
    simpa only [w, c, sub_eq_add_neg, mul_neg, neg_mul] using center_limit_eq hd hL hH q (-ε)
  have ht := ((hc.mul (hb.sqrt.pow d)).mul (Real.continuous_exp.continuousAt.tendsto.comp (lower_phase_limit (v:=w) hb hy))).mul hr
  rw [sqrt_one, one_pow, mul_one, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, hw.eventually_gt_atTop 0,
    hb.eventually (lt_mem_nhds zero_lt_one)] with k hk hv hB
  have hp : 0 < predicted d k L (w k) (B k) := by unfold predicted; positivity
  simp only [Function.comp_apply]
  rw [mul_assoc (log (k:ℝ)^q) (center _ _ _ _), mul_assoc (log (k:ℝ)^q),
    ← predicted_factor hk hv hB, mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem A1_mass (hd : 0 < d) (hL : 1 < L) (ε : ℝ) :
    Tendsto (fun k => model k 0 d L
      ((profile d 0 (profileConstant d L (1-1/L^d) - ε) k / k)^2) 1)
      atTop (𝓝 ((1-1/L^d) * exp (-2*ε))) := by
  have hl := one_lt_pow₀ hL hd.ne'
  have hH : 0 < 1-1/L^d := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hl)).mpr hl)
  simpa only [pow_zero, one_mul, exp_zero, mul_one] using
    lower_mass_limit (q := 0) (B := fun _ => 1) (ε := ε) (y := 0)
      hd (zero_lt_one.trans hL) hH (by simp)

end
end ConstrainedZeta.Hidden.Endpoint
