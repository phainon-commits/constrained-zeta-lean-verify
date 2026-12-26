import Analysis.UpperLaw
import Analysis.LowerScale

/-! Volume II A §2.4. Squeeze the minimum-gap and width profiles using
feasible pairs at every sufficiently large order. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

variable {d q : ℕ} {M : ℕ → NNReal} {t : ℕ → ℝ} {c : ℝ}

/-- Each shifted profile is achieved by actual functions with matching moments. -/
def LowerLaw (d q : ℕ) (M : ℕ → NNReal) (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    t k * lowerGap (profile d q (c-ε)) k ∈ gaps d (M k) k

/-- The two normalized errors vanish, at every order for Δ and at k = 2r+1 for W. -/
def ExactLaw (d q : ℕ) (M : ℕ → NNReal) (t : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun k : ℕ => (k:ℝ) * √(delta d (M k) k / t k) - profile d q c k)
    atTop (𝓝 0) ∧
  Tendsto (fun r : ℕ => (2*r+1:ℝ) * √(width d (M (2*r+1)) r / t (2*r+1)) -
    profile d q c (2*r+1)) atTop (𝓝 0)

theorem LowerLaw.delta_lower (hl : LowerLaw d q M t c)
    (hd : 0 < d) (ht : ∀ᶠ k in atTop, 0 < t k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (k : ℕ) in atTop,
      profile d q c k - ε ≤ (k:ℝ) * √(delta d (M k) k / t k) := by
  filter_upwards [hl ε hε, ht, (profile_atTop hd q (c-ε)).eventually_gt_atTop 0,
    eventually_gt_atTop 0] with k hk htk hv hk0
  have hb : BddAbove (gaps d (M k) k) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_,g,_,hg,_,_,rfl⟩
    exact hg.minimum_mem.2
  have he : lowerGap (profile d q (c-ε)) k ≤ delta d (M k) k / t k :=
    (le_div_iff₀ htk).mpr (by rw [mul_comm]; exact le_csSup hb hk)
  have hs := Real.sqrt_le_sqrt he
  rw [lowerGap, sqrt_sq (by positivity)] at hs
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k))
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  unfold profile
  ring

theorem LowerLaw.width_lower (hl : LowerLaw d q M t c)
    (hd : 0 < d) (ht : ∀ᶠ k in atTop, 0 < t k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, profile d q c (2*r+1) - ε ≤
      (2*r+1:ℝ) * √(width d (M (2*r+1)) r / t (2*r+1)) := by
  have hodd : Tendsto (fun r : ℕ => 2*r+1) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2*r+1 by omega) tendsto_id
  filter_upwards [hodd.eventually (hl.delta_lower hd ht hε), hodd.eventually ht] with r hr htr
  push_cast at hr
  refine hr.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by positivity))
  exact div_le_div_of_nonneg_right (delta_odd_le_width _ _ _) htr.le

private theorem profile_squeeze {y z : ℕ → ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, y k ≤ z k + ε)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, z k - ε ≤ y k) :
    Tendsto (fun k => y k - z k) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hl (-a/2) (by linarith)] with k hk
    linarith
  · intro a ha
    filter_upwards [hu (a/2) (by linarith)] with k hk
    linarith

theorem exactLaw_of_bounds (hd : 0 < d) (ht : ∀ᶠ k in atTop, 0 < t k)
    (hu : UpperLaw d q M t c) (hl : LowerLaw d q M t c) :
    ExactLaw d q M t c := by
  constructor
  · exact profile_squeeze hu.1 (fun _ hε => hl.delta_lower hd ht hε)
  · exact profile_squeeze hu.2 (fun _ hε => hl.width_lower hd ht hε)

end
end ConstrainedZeta.Hidden.Endpoint
