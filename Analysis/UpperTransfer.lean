import Analysis.UpperProfile
import Analysis.EndpointCube

/-! Volume II A §2.2. Transfer odd width bounds to all orders,
without changing the scale or the Lipschitz constant at the even orders. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

variable {d q : ℕ} {c : ℝ} {M : ℕ → NNReal} {t : ℕ → ℝ}

/-- Testing fewer moments preserves a feasible pair of functions. -/
theorem delta_le_odd_width {r k : ℕ} (hk : 2*r+1 ≤ k) (d : ℕ) (L : NNReal) :
    delta d L k ≤ width d L r := by
  refine le_trans ?_ (delta_odd_le_width d L r)
  apply csSup_le ⟨_, zero_gap _ _ _⟩
  rintro _ ⟨f,g,hf,hg,hz,hm,rfl⟩
  refine le_csSup (s := gaps d L (2*r+1)) ?_ ⟨f,g,hf,hg,hz,fun j hj hj' =>
    hm j hj (hj'.trans hk),rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨_,v,_,hv,_,_,rfl⟩
  exact hv.minimum_mem.2

/-- The negative log-log contribution is eventually dominated by the logarithm. -/
theorem profile_eventually_mono (hd : 0 < d) (q : ℕ) (c : ℝ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, n ≤ k → profile d q c n ≤ profile d q c k := by
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let A := ((d:ℝ) + q) / 2
  have ha : 0 ≤ A := by unfold A; positivity
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
    hlog.eventually_ge_atTop (A / d)] with n hn hln hnd
  intro k hnk
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have hle := log_le_log hnn (show (n:ℝ) ≤ k by exact_mod_cast hnk)
  have hlk : 0 < log (k:ℝ) := hln.trans_le hle
  have hl := log_le_sub_one_of_pos (div_pos hlk hln)
  rw [log_div hlk.ne' hln.ne', div_sub_one hln.ne'] at hl
  have hc : A / log (n:ℝ) ≤ d := by
    exact (div_le_iff₀ hln).mpr (by rw [mul_comm]; exact (div_le_iff₀ hd').mp hnd)
  have hdiff : A * (log (log (k:ℝ)) - log (log (n:ℝ))) ≤ d * (log (k:ℝ) - log (n:ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left hl ha) ?_
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hle)
  unfold profile
  unfold A at hdiff
  linarith

theorem profile_order_limit (d q : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ => profile d q c n / (n:ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => log (n:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hv := (profile_div_log d q c).mul he
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := log_pos hn'
  rw [← mul_div_assoc, div_mul_cancel₀ _ hl.ne']

/-- An even order uses its preceding odd order, with the same parameters M k and t k. -/
theorem delta_upper_transfer (hd : 0 < d) (ht : ∀ᶠ (k : ℕ) in atTop, 0 < t k)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ (k : ℕ) in atTop, ∀ r : ℕ, (2*r+1 = k ∨ 2*r+1+1 = k) →
      width d (M k) r ≤ t k * (profile d q (c+ε) (2*r+1) / (2*r+1:ℝ))^2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (k : ℕ) in atTop,
      (k:ℝ) * √(delta d (M k) k / t k) ≤ profile d q c k + ε := by
  intro ε hε
  have he := half_pos hε
  have hp : ∀ᶠ n in atTop, 0 < profile d q (c+ε/2) n ∧
      profile d q (c+ε/2) n / (n:ℝ) < ε/2 ∧
      ∀ k : ℕ, n ≤ k → profile d q c n ≤ profile d q c k := by
    exact ((profile_atTop hd q _).eventually_gt_atTop 0).and
      (((profile_order_limit d q _).eventually (gt_mem_nhds he)).and
        (profile_eventually_mono hd q c))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop (N+1), ht, hw _ he] with k hk htk hwk
  let r := (k-1)/2
  have hr : 2*r+1 = k ∨ 2*r+1+1 = k := by unfold r; omega
  let n := 2*r+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hnk : n ≤ k := by unfold n; omega
  have hkn : (k:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show k ≤ n+1 by unfold n; omega)
  obtain ⟨hv, hsmall, hmono⟩ := hN n (by unfold n; omega)
  let v := profile d q (c+ε/2) n
  have hw' : width d (M k) r ≤ t k * (v/(n:ℝ))^2 := by
    unfold v n
    push_cast
    exact hwk r hr
  have hdw : delta d (M k) k ≤ t k * (v/(n:ℝ))^2 :=
    (delta_le_odd_width hnk d (M k)).trans hw'
  have hpos := (div_pos hv hn).le
  have hs : √(delta d (M k) k / t k) ≤ v/(n:ℝ) := by
    rw [sqrt_le_iff, div_le_iff₀ htk, mul_comm _ (t k)]
    exact ⟨hpos, hdw⟩
  calc
    _ ≤ ((n:ℝ)+1) * (v/(n:ℝ)) :=
      mul_le_mul hkn hs (sqrt_nonneg _) (by positivity)
    _ = v + v/(n:ℝ) := by rw [add_mul, mul_div_cancel₀ _ hn.ne', one_mul]
    _ ≤ profile d q c k + ε := by
      have hshift : v = profile d q c n + ε/2 := by unfold v profile; ring
      change v / (n:ℝ) < ε/2 at hsmall
      linarith [hmono k hnk]

end
end ConstrainedZeta.Hidden.Endpoint

