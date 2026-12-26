import Analysis.UpperWidth
import Analysis.UpperTransfer
import Analysis.UpperAllowance
import Analysis.UpperWindow

/-! Volume II, §2.2. The upper sides of A1–A3, for all orders of Δ
and the odd orders used by W. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

variable {d q : ℕ} {M : ℕ → NNReal} {t : ℕ → ℝ} {c β : ℝ}

def WidthEstimate (d q : ℕ) (M : ℕ → NNReal) (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ (k : ℕ) in atTop, ∀ r : ℕ, 2*r+1=k →
    width d (M k) r ≤ t k * (profile d q (c+ε) k / k)^2

def UpperLaw (d q : ℕ) (M : ℕ → NNReal) (t : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ (k : ℕ) in atTop,
    (k:ℝ) * √(delta d (M k) k / t k) ≤ profile d q c k + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
    (2*r+1:ℝ) * √(width d (M (2*r+1)) r / t (2*r+1)) ≤ profile d q c (2*r+1) + ε)

theorem UpperLaw.of_width (hd : 0 < d) (ht : ∀ᶠ (k : ℕ) in atTop, 0 < t k)
    (h : WidthEstimate d q M t c)
    (hs : WidthEstimate d q (fun i => M (i+1)) (fun i => t (i+1)) c) :
    UpperLaw d q M t c := by
  constructor
  · apply delta_upper_transfer hd ht
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs ε hε)
    filter_upwards [h ε hε, eventually_ge_atTop (N+1)] with k hk hkn
    rintro r (rfl|rfl)
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hk r rfl
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
        hN (2*r+1) (by omega) r rfl
  · intro ε hε
    have hs' : Tendsto (fun r : ℕ => 2*r+1) atTop atTop :=
      tendsto_atTop_mono (fun r => show r ≤ 2*r+1 by omega) tendsto_id
    have hu : ∀ᶠ (k : ℕ) in atTop, ∀ r : ℕ, 2*r+1=k →
        (k:ℝ) * √(width d (M k) r / t k) ≤ profile d q c k + ε := by
      filter_upwards [h ε hε, ht, (profile_atTop hd q (c+ε)).eventually_gt_atTop 0,
        eventually_gt_atTop 0] with k hk htk hp hk0
      intro r hr
      have hle : width d (M k) r / t k ≤ (profile d q (c+ε) k / k)^2 :=
        (div_le_iff₀ htk).mpr (by rw [mul_comm]; exact hk r hr)
      have hsq := sqrt_le_sqrt hle
      rw [sqrt_sq (by positivity)] at hsq
      refine (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)).trans_eq ?_
      rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
      unfold profile
      ring
    filter_upwards [hs'.eventually hu] with r hr
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hr r rfl

theorem A1_upper (hd : 0 < d) {L : NNReal} (hL : 1 < (L:ℝ)) :
    UpperLaw d 0 (fun _ => L) (fun _ => 1)
      (1/2 * log (4*((L:ℝ)^d-1) / ((d.factorial:ℝ)*(d:ℝ)^d))) := by
  have hl := one_lt_pow₀ hL hd.ne'
  have hH : 0 < 1-1/(L:ℝ)^d :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hl)).mpr hl)
  have h : WidthEstimate d 0 (fun _ => L) (fun _ => 1)
      (profileConstant d L (1-1/(L:ℝ)^d)) := by
    intro ε hε
    refine eventual_width (b:=fun _ => 0) hd hL.le hH hε ?_ ?_ ?_
    · exact Eventually.of_forall fun _ => ⟨zero_lt_one, Or.inl le_rfl, (one_mul _).symm⟩
    · exact Eventually.of_forall fun _ => Or.inl le_rfl
    · simpa only [pow_zero,one_mul] using
        allowance_limit hd (profileConstant d L (1-1/(L:ℝ)^d)+ε) L
  have he : 4*((L:ℝ)^d-1) = 4*(L:ℝ)^d*(1-1/(L:ℝ)^d) := by
    have hp := zero_lt_one.trans hL
    field_simp
  rw [he]
  exact UpperLaw.of_width hd (Eventually.of_forall fun _ => zero_lt_one) h h

theorem A2_upper (hd : 0 < d) {L : NNReal} (hp : 0 < (L:ℝ)) (_hL : (L:ℝ) ≤ 1) :
    UpperLaw d 1 (fun _ => L) (fun _ => (L:ℝ))
      (1/2 * log (4 / (exp 1 * (d.factorial:ℝ)*(d:ℝ)^d))) := by
  have h : WidthEstimate d 1 (fun _ => L) (fun _ => (L:ℝ))
      (profileConstant d 1 (cap 0)) := by
    intro ε hε
    refine eventual_width (b:=fun _ => 0) hd le_rfl (cap_pos 0) hε ?_ ?_ ?_
    · exact Eventually.of_forall fun _ => ⟨hp, Or.inr le_rfl, (mul_one _).symm⟩
    · exact Eventually.of_forall fun _ => Or.inl le_rfl
    · simpa only [pow_one] using allowance_scaled_limit hd (profileConstant d 1 (cap 0)+ε)
        (tendsto_const_nhds (x:=(0:ℝ)))
  have he : 4 / (exp 1 * (d.factorial:ℝ)*(d:ℝ)^d) =
      4*(1:ℝ)^d*cap 0/((d.factorial:ℝ)*(d:ℝ)^d) := by
    simp only [cap, max_eq_left zero_le_one, exp_neg, one_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact UpperLaw.of_width hd (Eventually.of_forall fun _ => hp) h h

theorem window_width (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) :
    WidthEstimate d 1 M (fun k => (M k:ℝ)) (profileConstant d 1 (cap β)) := by
  intro ε hε
  let c := profileConstant d 1 (cap β)+ε
  refine eventual_width (b:=fun k => (profile d 1 c k - d)*(1-1/(M k:ℝ)))
    hd le_rfl (cap_pos β) hε ?_ ?_ ?_
  · filter_upwards [window_pos hd hw] with k hk using ⟨hk, Or.inr le_rfl, (mul_one _).symm⟩
  · exact Eventually.of_forall fun _ => Or.inr le_rfl
  · simpa only [pow_one] using allowance_scaled_limit hd c (window_profile hd hw c)

theorem A3_upper (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) :
    UpperLaw d 1 M (fun k => (M k:ℝ))
      (1/2 * log (4 * (max 1 β * exp (-max 1 β)) / ((d.factorial:ℝ)*(d:ℝ)^d))) := by
  have h := UpperLaw.of_width hd (window_pos hd hw) (window_width hd hw)
    (window_width hd (M:=fun i => M (i+1)) (window_succ hd hw))
  simpa only [profileConstant, one_pow, mul_one, cap] using h

end
end ConstrainedZeta.Hidden.Endpoint
