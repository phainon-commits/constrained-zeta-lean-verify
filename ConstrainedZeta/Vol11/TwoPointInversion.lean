import Std

/-!
# Volume 11: Two-Point Inversion Cancelling Common Localization Error

Formalizes core exact algebraic theorems from Volume 11 (`D-有共同定位误差的两点反演.md`)
in pure Lean 4.33.1 (`import Std`, zero `sorry`, zero custom axioms):

1. **Vol 11D §1–2 — Signed Exponential Moments `M_r = ∫_0^∞ (1 - w)^r e^{-w} dw`**:
   Defined by the exact integer recurrence `M 0 = 1`, `M (r + 1) = 1 - (r + 1) * M r`
   (matching the signed derangement numbers `M_r = (-1)^r D_r` of Volume 12).
2. **Vol 11D §2 — Exact Coefficient Cancellation (`kr_from_moment_combination`)**:
   Proves for every `r ≥ 1` that `r * M (r - 1) - M (r + 1) = r * M r = K_r`,
   explaining why `τ * r * M_{r-1} * W + M_{r+1} * V` simplifies identically to `K_r * L * W`
   at `V = -L * W`.
3. **Vol 11D §1 — Non-Vanishing of `K_r` for ALL `r ≥ 2` (`expMoment_nonzero_ge_2`, `kr_nonzero_ge_2`)**:
   Proves by alternating sign & magnitude induction that `|M_r| ≥ 1` (hence `K_r = r * M_r ≠ 0`)
   for EVERY `r ≥ 2`, ensuring the inversion formula (2) has a non-zero denominator at every order.
4. **Vol 11D §1 — Exact Two-Point Common-Error Cancellation (`two_point_localization_cancellation`)**:
   From `s_g(λ_j) - s_f(λ_j) = c_r * K_r * p_inv * L_j` (`j = 1, 2`),
   `s_f(λ_2) - s_f(λ_1) = Δ`, and `L_2 - L_1 = Δ` (independent of any arbitrary localization shift `δ_p`),
   deduces exact recovery `c_r = (s_g(λ_2) - s_g(λ_1) - Δ) / (K_r * p_inv * Δ)`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol11.TwoPointInversion

/-- Signed exponential moment `M_r = ∫_0^∞ (1 - w)^r e^{-w} dw` via exact recurrence
    `M_0 = 1`, `M_{r+1} = 1 - (r + 1) * M_r`. -/
def expMoment : Nat → Int
  | 0 => 1
  | r + 1 => 1 - ((r + 1 : Nat) : Int) * expMoment r

/-- Inversion coefficient `K_r = r * M_r` from Volume 11D Equation (1). -/
def Kcoeff (r : Nat) : Int :=
  (r : Int) * expMoment r

theorem expMoment_values :
    expMoment 0 = 1 ∧ expMoment 1 = 0 ∧ expMoment 2 = 1 ∧
    expMoment 3 = -2 ∧ expMoment 4 = 9 ∧ expMoment 5 = -44 := by
  decide

/-- **Vol 11D §2 (Exact Cancellation `r * M_{r-1} - M_{r+1} = K_r`)**:
    For every `r ≥ 1`, `r * M_{r-1} - M_{r+1} = r * M_r = K_r`. -/
theorem kr_from_moment_combination (r : Nat) (hr : 1 ≤ r) :
    (r : Int) * expMoment (r - 1) - expMoment (r + 1) = Kcoeff r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold Kcoeff
  have h1 : expMoment (m + 1) = 1 - ((m + 1 : Nat) : Int) * expMoment m := rfl
  have h2 : expMoment (m + 2) = 1 - ((m + 2 : Nat) : Int) * expMoment (m + 1) := rfl
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, h2]
  grind

/-- **Vol 11D §2 (Leading Term at `τ = L = -V / W`)**:
    Substituting `V = -L * W` into `L * r * M_{r-1} * W + M_{r+1} * V` gives `K_r * L * W`. -/
theorem leading_term_at_robin_root (r : Nat) (hr : 1 ≤ r) (L W V : Rat)
    (hV : V = -L * W) :
    L * (r : Rat) * (expMoment (r - 1) : Rat) * W + (expMoment (r + 1) : Rat) * V
    = (Kcoeff r : Rat) * L * W := by
  have hk := kr_from_moment_combination r hr
  have hkRat : ((r : Int) * expMoment (r - 1) - expMoment (r + 1) : Rat) = (Kcoeff r : Rat) := by
    exact_mod_cast hk
  rw [hV]
  have hcast : ((r : Int) * expMoment (r - 1) - expMoment (r + 1) : Rat)
      = (r : Rat) * (expMoment (r - 1) : Rat) - (expMoment (r + 1) : Rat) := by
    push_cast; rfl
  rw [hcast] at hkRat
  grind

/-- Alternating strict sign of `M_r` for all `r ≥ 2`: `M_{2k+2} ≥ 1` and `M_{2k+3} ≤ -2`. -/
theorem expMoment_alternating_bounds (k : Nat) :
    1 ≤ expMoment (2 * k + 2) ∧ expMoment (2 * k + 3) ≤ -2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he1 : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by omega
    have he2 : 2 * (k + 1) + 3 = (2 * k + 4) + 1 := by omega
    have heven : 1 ≤ expMoment (2 * (k + 1) + 2) := by
      rw [he1]
      change 1 ≤ 1 - (((2 * k + 3) + 1 : Nat) : Int) * expMoment (2 * k + 3)
      have hpos : (0 : Int) < ((2 * k + 3 + 1 : Nat) : Int) := by omega
      have hneg : 2 ≤ -expMoment (2 * k + 3) := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hpos)
      grind
    have hodd : expMoment (2 * (k + 1) + 3) ≤ -2 := by
      rw [he2]
      have h4 : 2 * k + 4 = 2 * (k + 1) + 2 := by omega
      change 1 - (((2 * k + 4) + 1 : Nat) : Int) * expMoment (2 * k + 4) ≤ -2
      rw [h4]
      have h5 : (5 : Int) ≤ (((2 * k + 4) + 1 : Nat) : Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_left heven (by omega : (0 : Int) ≤ (((2 * k + 4) + 1 : Nat) : Int))
      grind
    exact ⟨heven, hodd⟩

/-- **Vol 11D §1 (`K_r ≠ 0` for all `r ≥ 2`)**:
    Every order `r ≥ 2` has non-zero inversion coefficient `K_r = r * M_r ≠ 0`. -/
theorem kr_nonzero_ge_2 (r : Nat) (hr : 2 ≤ r) : Kcoeff r ≠ 0 := by
  have hm_neq : expMoment r ≠ 0 := by
    by_cases hev : r % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, r = 2 * k + 2 := ⟨(r - 2) / 2, by omega⟩
      rw [hk]
      have := (expMoment_alternating_bounds k).1
      omega
    · obtain ⟨k, hk⟩ : ∃ k, r = 2 * k + 3 := ⟨(r - 3) / 2, by omega⟩
      rw [hk]
      have := (expMoment_alternating_bounds k).2
      omega
  unfold Kcoeff
  intro h0
  cases Int.mul_eq_zero.mp h0 with
  | inl hr0 => omega
  | inr hm0 => exact hm_neq hm0

/-- **Vol 11D §1 Equation (2) (Two-Point Common Localization Error Cancellation)**:
    Given two readings at `λ_1, λ_2` sharing any arbitrary localization shift `δ_p`,
    if `s_g(λ_j) - s_f(λ_j) = c_r * K_r * p_inv * L_j`, `s_f(λ_2) - s_f(λ_1) = Δ`,
    and `L_2 - L_1 = Δ`, then subtracting cancels `δ_p` and recovers `c_r` identically. -/
theorem two_point_localization_cancellation
    (sg1 sg2 sf1 sf2 L1 L2 c_r K_r p_inv Δ : Rat)
    (hK : K_r ≠ 0) (hp : p_inv ≠ 0) (hΔ : Δ ≠ 0)
    (h1 : sg1 - sf1 = c_r * K_r * p_inv * L1)
    (h2 : sg2 - sf2 = c_r * K_r * p_inv * L2)
    (hsf : sf2 - sf1 = Δ)
    (hL : L2 - L1 = Δ) :
    (sg2 - sg1 - Δ) / (K_r * p_inv * Δ) = c_r := by
  have hnum : sg2 - sg1 - Δ = c_r * (K_r * p_inv * Δ) := by
    grind
  have hden : K_r * p_inv * Δ ≠ 0 := by
    intro h
    cases Rat.mul_eq_zero.mp h with
    | inl hkp =>
      cases Rat.mul_eq_zero.mp hkp with
      | inl hk0 => exact hK hk0
      | inr hp0 => exact hp hp0
    | inr hΔ0 => exact hΔ hΔ0
  have hinv := Rat.mul_inv_cancel (K_r * p_inv * Δ) hden
  rw [hnum, Rat.div_def]
  calc
    c_r * (K_r * p_inv * Δ) * (K_r * p_inv * Δ)⁻¹
      = c_r * ((K_r * p_inv * Δ) * (K_r * p_inv * Δ)⁻¹) := by grind
    _ = c_r * 1 := by rw [hinv]
    _ = c_r := by grind

#print axioms expMoment_values
#print axioms kr_from_moment_combination
#print axioms leading_term_at_robin_root
#print axioms expMoment_alternating_bounds
#print axioms kr_nonzero_ge_2
#print axioms two_point_localization_cancellation

end ConstrainedZeta.Vol11.TwoPointInversion
