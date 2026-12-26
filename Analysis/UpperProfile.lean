import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Volume II A §2.2. The common logarithmic scale in A1 (q = 0)
and A2–A3 (q = 1), including the exact limiting constant. -/

set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

def profile (d q : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  d * log (k:ℝ) - ((d:ℝ) + q) / 2 * log (log (k:ℝ)) + c

def center (d : ℕ) (L v : ℝ) (k : ℕ) : ℝ :=
  (d.factorial:ℝ) / (4 * L^d) * (v / (k:ℝ)^2)^d * exp (2*v)

def profileConstant (d : ℕ) (L H : ℝ) : ℝ :=
  (1/2) * log (4 * L^d * H / ((d.factorial:ℝ) * (d:ℝ)^d))

private theorem log_nat_atTop : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem profile_div_log (d q : ℕ) (c : ℝ) :
    Tendsto (fun k : ℕ => profile d q c k / log (k:ℝ)) atTop (𝓝 (d:ℝ)) := by
  have ht : Tendsto (fun k : ℕ => log (log (k:ℝ)) / log (k:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat_atTop
  have hv := ((tendsto_const_nhds (x := (d:ℝ))).sub
    (ht.const_mul (((d:ℝ) + q) / 2))).add
      ((tendsto_inv_atTop_zero.comp log_nat_atTop).const_mul c)
  rw [mul_zero, mul_zero, sub_zero, add_zero] at hv
  apply hv.congr'
  filter_upwards [log_nat_atTop.eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, profile]
  field_simp

theorem profile_bounds {d : ℕ} (hd : 0 < d) (q : ℕ) (c : ℝ) :
    ∀ᶠ (k : ℕ) in atTop, (d:ℝ)/2 * log (k:ℝ) ≤ profile d q c k ∧
      profile d q c k ≤ 2 * (d:ℝ) * log (k:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv := profile_div_log d q c
  filter_upwards [log_nat_atTop.eventually_gt_atTop 0,
    hv.eventually (lt_mem_nhds (by linarith : (d:ℝ)/2 < d)),
    hv.eventually (gt_mem_nhds (by linarith : (d:ℝ) < 2*d))] with k hk h₁ h₂
  exact ⟨((lt_div_iff₀ hk).mp h₁).le, ((div_lt_iff₀ hk).mp h₂).le⟩

theorem profile_atTop {d : ℕ} (hd : 0 < d) (q : ℕ) (c : ℝ) :
    Tendsto (profile d q c) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (log_nat_atTop.const_mul_atTop
    (show (0:ℝ) < d/2 by positivity))
  filter_upwards [profile_bounds hd q c] with k hk using hk.1

/-- The logarithmic factor cancels exactly before taking a limit. -/
theorem center_profile (d q : ℕ) (L c : ℝ) {k : ℕ} (hk : 1 < k) :
    log (k:ℝ)^q * center d L (profile d q c k) k =
      (d.factorial:ℝ) / (4 * L^d) * (profile d q c k / log (k:ℝ))^d * exp (2*c) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := zero_lt_one.trans hk'
  have hl := log_pos hk'
  have he : exp (2 * profile d q c k) =
      ((k:ℝ)^2)^d / (log (k:ℝ)^d * log (k:ℝ)^q) * exp (2*c) := by
    rw [show 2 * profile d q c k = (d:ℝ) * (2 * log (k:ℝ)) -
        ((d:ℝ) * log (log (k:ℝ)) + (q:ℝ) * log (log (k:ℝ))) + 2*c by
          unfold profile; ring,
      exp_add, exp_sub, exp_add, exp_nat_mul, exp_nat_mul, exp_nat_mul, two_mul,
      exp_add, exp_log hk0, exp_log hl, ← sq]
  rw [center, he, div_pow, div_pow]
  field_simp

theorem center_limit (d q : ℕ) (L c : ℝ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^q * center d L (profile d q c k) k) atTop
      (𝓝 ((d.factorial:ℝ) / (4 * L^d) * (d:ℝ)^d * exp (2*c))) := by
  apply ((((profile_div_log d q c).pow d).const_mul
    ((d.factorial:ℝ) / (4 * L^d))).mul_const (exp (2*c))).congr'
  filter_upwards [eventually_gt_atTop 1] with k hk using (center_profile d q L c hk).symm

variable {d : ℕ} {L H ε : ℝ}

theorem center_constant (hd : 0 < d) (hL : 0 < L) (hH : 0 < H) (ε : ℝ) :
    (d.factorial:ℝ) / (4 * L^d) * (d:ℝ)^d *
      exp (2 * (profileConstant d L H + ε)) = H * exp (2*ε) := by
  have hp : 0 < (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [mul_add, exp_add, profileConstant, ← mul_assoc (2:ℝ), show (2:ℝ)*(1/2) = 1 by norm_num,
    one_mul, exp_log (by positivity)]
  field_simp

theorem center_limit_eq (hd : 0 < d) (hL : 0 < L) (hH : 0 < H) (q : ℕ) (ε : ℝ) :
    Tendsto (fun k : ℕ => log (k:ℝ)^q *
      center d L (profile d q (profileConstant d L H + ε) k) k) atTop (𝓝 (H * exp (2*ε))) := by
  rw [← center_constant hd hL hH ε]
  exact center_limit _ _ _ _

theorem center_constant_gt (hd : 0 < d) (hL : 0 < L) (hH : 0 < H) (hε : 0 < ε) :
    H < (d.factorial:ℝ) / (4 * L^d) * (d:ℝ)^d *
      exp (2 * (profileConstant d L H + ε)) := by
  rw [center_constant hd hL hH ε]
  exact lt_mul_of_one_lt_right hH (one_lt_exp_iff.mpr (by positivity))

theorem center_eventually_gt (hd : 0 < d) (hL : 0 < L) (hH : 0 < H)
    (hε : 0 < ε) (q : ℕ) :
    ∀ᶠ (k : ℕ) in atTop, H < log (k:ℝ)^q *
      center d L (profile d q (profileConstant d L H + ε) k) k := by
  exact (center_limit d q L _).eventually (lt_mem_nhds (center_constant_gt hd hL hH hε))

theorem center_eventually_lt (hd : 0 < d) (hL : 0 < L) (hH : 0 < H)
    (hε : 0 < ε) (q : ℕ) :
    ∀ᶠ (k : ℕ) in atTop, log (k:ℝ)^q *
      center d L (profile d q (profileConstant d L H - ε) k) k < H := by
  rw [sub_eq_add_neg]
  have ht : H * exp (2 * -ε) < H :=
    mul_lt_of_lt_one_right hH (exp_lt_one_iff.mpr (by linarith))
  exact (center_limit_eq hd hL hH q (-ε)).eventually (gt_mem_nhds ht)

end
end ConstrainedZeta.Hidden.Endpoint
