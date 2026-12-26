import Analysis.LowerScale

/-! Volume II A §2.4. Mass of the connecting density and the remaining atom.
The logarithmic power 0 covers A1, and power 1 covers A2 and A3. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

def fillMass (d : ℕ) (L δ a B η : ℝ) :=
  d*(a-δ)/L + ((B-a)/L+η)^d - η^d

def lowerReserve (d : ℕ) (L : ℝ) (v J B : ℕ → ℝ) (k : ℕ) :=
  1 - J k - fillMass d L (lowerGap v k) (lowerCut k) (B k) (lowerEta d v J k)

private theorem scaled_pow_sub {f g w : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (hw : Tendsto (fun k => w k * (f k - g k)) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun k => w k * (f k ^ n - g k ^ n)) atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ((hf.pow n).mul hw).add (ih.mul hg)
    rw [mul_zero, zero_mul, add_zero] at h
    apply h.congr'
    filter_upwards with k
    rw [pow_succ, pow_succ]
    ring

variable {d : ℕ} {v J B : ℕ → ℝ} {L : ℝ}

theorem fillMass_scaled (hd : 0 < d)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (hj : ∀ᶠ k in atTop, J k ∈ Set.Icc (0:ℝ) 1)
    {b : ℝ} (hb : Tendsto B atTop (𝓝 b)) (L : ℝ) (p : ℕ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p *
      (fillMass d L (lowerGap v k) (lowerCut k) (B k) (lowerEta d v J k) - (B k/L)^d))
      atTop (𝓝 0) := by
  let w := fun k : ℕ => log (k:ℝ)^p
  let f := fun k => (B k - lowerCut k)/L + lowerEta d v J k
  let g := fun k => B k/L
  have ha : Tendsto lowerCut atTop (𝓝 0) := by simpa using lowerCut_scaled 0
  have he : Tendsto (lowerEta d v J) atTop (𝓝 0) := by simpa using lowerEta_scaled hd hv hj 0
  have hf : Tendsto f atTop (𝓝 (b/L)) := by
    simpa only [sub_zero, add_zero, f] using (((hb.sub ha).div_const L).add he)
  have hg : Tendsto g atTop (𝓝 (b/L)) := hb.div_const L
  have hw : Tendsto (fun k => w k * (f k - g k)) atTop (𝓝 0) := by
    have h := (lowerEta_scaled hd hv hj p).sub ((lowerCut_scaled p).div_const L)
    rw [zero_div, sub_zero] at h
    apply h.congr'
    filter_upwards with k
    unfold w f g
    ring
  have hn := scaled_pow_sub hf hg hw d
  have hz : Tendsto (fun k => w k * (lowerEta d v J k ^ d)) atTop (𝓝 0) := by
    have h := scaled_pow_sub (w := w) he (tendsto_const_nhds (x := (0:ℝ)))
      (by simpa only [w, sub_zero] using lowerEta_scaled hd hv hj p) d
    simpa only [zero_pow hd.ne', sub_zero] using h
  have h₁ := (((lowerCut_scaled p).sub (lowerGap_scaled hv p)).const_mul (d:ℝ)).div_const L
  have ht := (h₁.add hn).sub hz
  simp only [sub_zero, mul_zero, zero_div, add_zero] at ht
  apply ht.congr'
  filter_upwards with k
  unfold w f g fillMass
  ring

variable {p : ℕ} {C H b : ℝ}

theorem lowerReserve_limit (hd : 0 < d)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (hj : ∀ᶠ k in atTop, J k ∈ Set.Icc (0:ℝ) 1)
    (hb : Tendsto B atTop (𝓝 b))
    (hh : Tendsto (fun k : ℕ => log (k:ℝ)^p * (1 - (B k/L)^d)) atTop (𝓝 H))
    (hc : Tendsto (fun k : ℕ => log (k:ℝ)^p * J k) atTop (𝓝 C)) :
    Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerReserve d L v J B k) atTop (𝓝 (H - C)) := by
  have ht := (hh.sub hc).sub (fillMass_scaled hd hv hj hb L p)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with k
  unfold lowerReserve
  ring

theorem lowerReserve_eventually (hd : 0 < d)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (hj : ∀ᶠ k in atTop, J k ∈ Set.Icc (0:ℝ) 1)
    (hb : Tendsto B atTop (𝓝 b))
    (hh : Tendsto (fun k : ℕ => log (k:ℝ)^p * (1 - (B k/L)^d)) atTop (𝓝 H))
    (hc : Tendsto (fun k : ℕ => log (k:ℝ)^p * J k) atTop (𝓝 C))
    (hCH : C < H) :
    ∀ᶠ k in atTop, d * lowerGap v k / L < lowerReserve d L v J B k := by
  have hδ := ((lowerGap_scaled hv p).const_mul (d:ℝ)).div_const L
  rw [mul_zero, zero_div] at hδ
  have hr := lowerReserve_limit hd hv hj hb hh hc
  filter_upwards [hδ.eventually_lt hr (sub_pos.mpr hCH), eventually_gt_atTop 1] with k hk hk1
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk1)
  apply (mul_lt_mul_iff_right₀ (pow_pos hl p)).mp
  rw [mul_div_assoc', mul_left_comm]
  exact hk

/-- In particular the reserve beats every fixed multiple of the gap. -/
theorem lowerReserve_ratio (hd : 0 < d)
    (hv : Tendsto (fun k : ℕ => v k / log (k:ℝ)) atTop (𝓝 (d:ℝ)))
    (hr : Tendsto (fun k : ℕ => log (k:ℝ)^p * lowerReserve d L v J B k) atTop (𝓝 H))
    (hH : 0 < H) :
    Tendsto (fun k => lowerReserve d L v J B k / lowerGap v k) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  have hx := (lowerGap_scaled hv p).const_mul x
  rw [mul_zero] at hx
  filter_upwards [hx.eventually_lt hr hH, lowerGap_cut hd hv, eventually_gt_atTop 1]
    with k hk hδ hk1
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk1)
  apply (le_div_iff₀ hδ.1).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hl p)).mp
  rw [mul_left_comm]
  exact hk.le

end
end ConstrainedZeta.Hidden.Endpoint

