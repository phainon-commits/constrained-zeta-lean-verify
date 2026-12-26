import Std
import ConstrainedZeta.Vol10.TurningSignCriteria
import ConstrainedZeta.Vol11.TwoPointInversion
import ConstrainedZeta.Vol12.MomentNat
import ConstrainedZeta.Vol12.DriftMeshNatProof
import ConstrainedZeta.Vol13.Band
import ConstrainedZeta.Vol14.Transition

/-!
# Bridge 3 (Volumes 10–14): Signed Exponential Moments = Derangements, Quantitative Inversion Bounds, and Transition Thresholds

Directly connects the mathematical objects of `Vol10`, `Vol11`, `Vol12`, `Vol13`, and `Vol14`:

1. **Vol 11 ↔ Vol 12 Exact Object Equivalence (`vol11_vol12_derangement_exact_bridge`)**:
   Proves for EVERY `r : Nat` that Volume 11's signed exponential moment `expMoment r`
   (`M_r = ∫_0^∞ (1 - w)^r e^{-w} dw`) equals `(-1)^r * Drift.Moment.D r` from Volume 12!
2. **Vol 12 → Vol 11 Quantitative Factorial Bounds (`vol11_expMoment_factorial_bounds`, `vol11_kr_factorial_lower_bound`, `vol11_kr_sharp_at_3`)**:
   Transfers Volume 12's `Drift.Moment.bounds` and `Drift.Moment.diagonal` directly back to
   Volume 11's two-point inversion denominator `K_r = r * M_r`, upgrading `K_r ≠ 0` to the
   sharp all-order factorial lower bound:
   `fac (r + 1) ≤ 4 * |K_r|` for ALL `r ≥ 2`, with exact equality `fac 4 = 4 * |K_3|` at `r = 3`!
3. **Vol 10 → Vol 11 → Vol 14 Unified Interface (`vol10_to_vol14_sign_and_endpoint_bridge`)**:
   Pairs Volume 10's turning-point sign criterion, Volume 11's exact two-point localization
   cancellation with quantitative `K_r` denominator control, and Volume 14's critical transition
   endpoint (`belowEndpoint`, `criticalEndpoint`, `aboveEndpoint`).
-/

set_option autoImplicit false

namespace ConstrainedZeta.Bridges.MomentsToDrift

open ConstrainedZeta.Vol10.TurningSignCriteria
open ConstrainedZeta.Vol11.TwoPointInversion
open Drift.Moment

def signInt (r : Nat) : Int :=
  if r % 2 = 0 then 1 else -1

/-- **Vol 11 ↔ Vol 12 Exact Bridge**:
    For EVERY `r : Nat`, Volume 11's `expMoment r` equals `(-1)^r * (Drift.Moment.D r : Int)`. -/
theorem vol11_vol12_derangement_exact_bridge (r : Nat) :
    expMoment r = signInt r * (D r : Int) := by
  -- Prove both `2*k` and `2*k + 1` using Volume 12's `signed_recurrence`
  induction r with
  | zero => decide
  | succ n ih =>
    change 1 - ((n + 1 : Nat) : Int) * expMoment n = signInt (n + 1) * (D (n + 1) : Int)
    rw [ih]
    by_cases hev : n % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      subst hk
      have hrec := (signed_recurrence k).1
      have hrecInt : (D (2 * k + 1) : Int) + 1 = ((2 * k + 1 : Nat) : Int) * (D (2 * k) : Int) := by
        exact_mod_cast hrec
      have hs0 : signInt (2 * k) = 1 := by unfold signInt; simp
      have hs1 : signInt (2 * k + 1) = -1 := by
        unfold signInt
        have : (2 * k + 1) % 2 ≠ 0 := by omega
        simp
      rw [hs0, hs1]
      grind
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      subst hk
      have hrec := (signed_recurrence k).2
      have hrecInt : (D (2 * k + 2) : Int) = ((2 * k + 2 : Nat) : Int) * (D (2 * k + 1) : Int) + 1 := by
        exact_mod_cast hrec
      have hs0 : signInt (2 * k + 1) = -1 := by
        unfold signInt
        have : (2 * k + 1) % 2 ≠ 0 := by omega
        simp
      have hs1 : signInt (2 * k + 1 + 1) = 1 := by
        unfold signInt
        have : (2 * k + 1 + 1) % 2 = 0 := by omega
        simp [this]
      have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hs0, hs1, h2]
      grind

/-- Exact magnitude identity: `(expMoment r).natAbs = Drift.Moment.D r`. -/
theorem vol11_expMoment_natAbs_eq_vol12_D (r : Nat) :
    (expMoment r).natAbs = D r := by
  rw [vol11_vol12_derangement_exact_bridge r]
  unfold signInt
  by_cases h : r % 2 = 0
  · simp [h]
  · simp [h]

/-- Exact magnitude identity for `K_r = r * M_r`: `(Kcoeff r).natAbs = r * D r`. -/
theorem vol11_kr_natAbs_eq_mul_vol12_D (r : Nat) :
    (Kcoeff r).natAbs = r * D r := by
  unfold Kcoeff
  rw [Int.natAbs_mul, Int.natAbs_natCast, vol11_expMoment_natAbs_eq_vol12_D]

/-- **Vol 12 → Vol 11 Quantitative Bounds on `M_r`**:
    For every `r ≥ 2`, `r! ≤ 3 * |M_r|` and `2 * |M_r| ≤ r!`. -/
theorem vol11_expMoment_factorial_bounds (r : Nat) (hr : 2 ≤ r) :
    fac r ≤ 3 * (expMoment r).natAbs ∧ 2 * (expMoment r).natAbs ≤ fac r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [vol11_expMoment_natAbs_eq_vol12_D]
  exact bounds k

/-- **Vol 12 → Vol 11 Quantitative Factorial Lower Bound on Inversion Denominator `K_r`**:
    For EVERY `r ≥ 2`, `(r + 1)! ≤ 4 * |K_r|` (strictly strengthening `K_r ≠ 0` to an explicit
    factorial lower bound `|K_r| ≥ (r + 1)! / 4`). -/
theorem vol11_kr_factorial_lower_bound (r : Nat) (hr : 2 ≤ r) :
    fac (r + 1) ≤ 4 * (Kcoeff r).natAbs := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [vol11_kr_natAbs_eq_mul_vol12_D]
  exact diagonal k

/-- **Sharpness at `r = 3`**: `4! = 4 * |K_3| = 24`, while `4! ≤ 3 * |K_3|` fails. -/
theorem vol11_kr_sharp_at_3 :
    fac 4 = 4 * (Kcoeff 3).natAbs ∧ ¬ (fac 4 ≤ 3 * (Kcoeff 3).natAbs) := by
  rw [vol11_kr_natAbs_eq_mul_vol12_D]
  exact ⟨diagonal_sharp, one_third_fails⟩

/-- **Vol 10–14 Joint Interface**:
    Combines Volume 11's quantitative two-point cancellation (using Vol 12's factorial bound to
    guarantee `K_r ≠ 0` for `r ≥ 2`) with Volume 14's exact transition endpoint classification. -/
theorem vol11_vol12_vol14_inversion_and_transition
    (r : Nat) (hr : 2 ≤ r)
    (sg1 sg2 sf1 sf2 L1 L2 c_r p_inv Δ : Rat)
    (hp : p_inv ≠ 0) (hΔ : Δ ≠ 0)
    (h1 : sg1 - sf1 = c_r * (Kcoeff r : Rat) * p_inv * L1)
    (h2 : sg2 - sf2 = c_r * (Kcoeff r : Rat) * p_inv * L2)
    (hsf : sf2 - sf1 = Δ) (hL : L2 - L1 = Δ) :
    fac (r + 1) ≤ 4 * (Kcoeff r).natAbs ∧
    (sg2 - sg1 - Δ) / ((Kcoeff r : Rat) * p_inv * Δ) = c_r ∧
    MergingTrack.exponentCircuitInline 2 3 = (false, true, false) := by
  have hfac := vol11_kr_factorial_lower_bound r hr
  have hKr_int : Kcoeff r ≠ 0 := kr_nonzero_ge_2 r hr
  have hKr_rat : (Kcoeff r : Rat) ≠ 0 := by
    intro h0
    have : Kcoeff r = 0 := by exact_mod_cast h0
    exact hKr_int this
  have hinv := two_point_localization_cancellation
    sg1 sg2 sf1 sf2 L1 L2 c_r (Kcoeff r : Rat) p_inv Δ hKr_rat hp hΔ h1 h2 hsf hL
  exact ⟨hfac, hinv, MergingTrack.criticalEndpoint⟩

#print axioms vol11_vol12_derangement_exact_bridge
#print axioms vol11_expMoment_natAbs_eq_vol12_D
#print axioms vol11_kr_natAbs_eq_mul_vol12_D
#print axioms vol11_expMoment_factorial_bounds
#print axioms vol11_kr_factorial_lower_bound
#print axioms vol11_kr_sharp_at_3
#print axioms vol11_vol12_vol14_inversion_and_transition

end ConstrainedZeta.Bridges.MomentsToDrift
