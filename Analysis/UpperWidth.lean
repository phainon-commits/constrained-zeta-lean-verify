import Analysis.UpperBarrier
import Analysis.UpperCube

/-! Volume II A §2.2. An eventual upper bound on the entire Rayleigh-width
class from a single asymptotic bound on the scalar allowance. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

theorem profile_small (d q : ℕ) (c : ℝ) :
    Tendsto (fun i : ℕ => (profile d q c i / i)^2) atTop (𝓝 0) := by
  have he : Tendsto (fun i : ℕ => log (i:ℝ) / i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hl := ((profile_div_log d q c).mul he).pow 2
  norm_num at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with i hi
  have hv := log_pos (show 1 < (i:ℝ) by exact_mod_cast hi)
  rw [div_mul_div_cancel₀ hv.ne']

theorem width_step {d k r : ℕ} {M : NNReal} {t L b v : ℝ}
    (hd : 0 < d) (hk : 2*r+1=k) (ht : 0 < t) (htM : 1 ≤ t ∨ (M:ℝ) ≤ t)
    (hML : (M:ℝ) = t*L) (hL : 1 ≤ L) (hv : (d:ℝ) < v)
    (hδ : (v/k)^2 < 1/2)
    (hb : b ≤ 0 ∨ b ≤ (v-d)*(1-1/t))
    (hcut : 2 * cut k ≤ k) (ha : 0 ≤ edge k ∧ edge k ≤ 1/2)
    (hexp : ∀ B : ℝ, 1/2 ≤ B → B ≤ 1 →
      exp (-((2*cut k:ℕ) : ℝ) * edge k / B) ≤ 1 / (k:ℝ))
    (hbar : ∀ B ∈ Set.Icc (1/2:ℝ) 1, 0 < relative d k L v B ∧
        allowance d L v (edge k) b k < center d L v k * relative d k L v B) :
    width d M r ≤ t*(v/k)^2 := by
  have hk' : 0 < k := by omega
  have hv' : 0 < v := (Nat.cast_nonneg d).trans_lt hv
  have hpos : 0 < (v/k)^2 := by positivity
  let m := r-cut k
  have hm : m+cut k = r := by unfold m; omega
  have hl : lead k = 2*m+1 := by unfold lead; omega
  apply csSup_le
  · exact ⟨_,_,zero_admissible d M,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  by_contra! h
  have hr : minimum f + t*(v/k)^2 ≤ rayleigh (uniformCube d) f (m+cut k) := by
    rw [hm]
    linarith
  obtain ⟨B,hB,htB,hI⟩ := hf.upper_cube ht htM hML hL hd hpos hδ ha.1 ha.2 hr
  rw [← hl] at hI
  have hb' : B = 1/2 ∨ b ≤ (v-d)*(1-B) := by
    rcases htB with h|h
    · exact Or.inl h
    right
    rcases hb with hb|hb
    · exact hb.trans (mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hB.2))
    · exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (sub_nonneg.mpr hv.le))
  have hx := hbar B hB
  apply hx.2.not_ge
  refine (relative_le hk' hv (by linarith [hB.1]) hB.2 (zero_lt_one.trans_le hL) hx.1).trans ?_
  apply allowance_bound hL hv ha.1 ha.2 hB.1 hB.2 hb'
  apply hI.trans
  split
  · exact le_rfl
  · exact add_le_add_right (hexp B hB.1 hB.2) _

theorem eventual_width {d q : ℕ} {L H ε : ℝ} {M : ℕ → NNReal} {t b : ℕ → ℝ}
    (hd : 0 < d) (hL : 1 ≤ L) (hH : 0 < H) (hε : 0 < ε)
    (hM : ∀ᶠ k in atTop, 0 < t k ∧ (1 ≤ t k ∨ (M k:ℝ) ≤ t k) ∧ (M k:ℝ) = t k * L)
    (hb : ∀ᶠ k in atTop, b k ≤ 0 ∨ b k ≤
      (profile d q (profileConstant d L H + ε) k - d) * (1-1/t k))
    (hc : Tendsto (fun k : ℕ => log k ^ q *
      allowance d L (profile d q (profileConstant d L H + ε) k) (edge k) (b k) k)
      atTop (𝓝 H)) :
    ∀ᶠ k in atTop, ∀ r : ℕ, 2*r+1=k →
      width d (M k) r ≤ t k * (profile d q (profileConstant d L H + ε) k / k)^2 := by
  let c := profileConstant d L H + ε
  have hbar := strict_barrier hd (zero_lt_one.trans_le hL) hH hε hc
  filter_upwards [hM,hb,hbar,cut_le,edge_bounds,cut_exp_le,
    (profile_atTop hd q c).eventually_gt_atTop (d:ℝ),
    (profile_small d q c).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with k hM' hb' hB hcut ha hexp hv hδ
  intro r hr
  exact width_step hd hr hM'.1 hM'.2.1 hM'.2.2 hL hv hδ hb' hcut ha hexp hB

end
end ConstrainedZeta.Hidden.Endpoint
