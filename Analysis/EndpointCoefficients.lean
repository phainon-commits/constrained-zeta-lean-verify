import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Volume II A §3. Coefficients of the shifted first-kind Chebyshev polynomial. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

noncomputable section

/-- The coefficient of the j-th power in the shifted Chebyshev expansion. -/
def coef (k j : ℕ) : ℝ :=
  4 ^ j * (k : ℝ) / ((k + j : ℕ) : ℝ) * ((k + j).choose (2 * j) : ℝ)

theorem coef_nonneg (k j : ℕ) : 0 ≤ coef k j := by
  unfold coef
  positivity

theorem coef_zero {k : ℕ} (hk : 0 < k) : coef k 0 = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  simp [coef, hk']

theorem coef_eq_zero_of_lt {k j : ℕ} (h : k < j) : coef k j = 0 := by
  have h' : k + j < 2 * j := by omega
  simp [coef, Nat.choose_eq_zero_of_lt h']

/-- For positive k the quotient in the coefficient is the average of adjacent
binomial coefficients. The form with k = n + 1 avoids truncated subtraction. -/
private theorem coef_succ_eq (n j : ℕ) :
    coef (n + 1) j =
      4 ^ j / 2 *
        (((n + j + 1).choose (2 * j) : ℝ) + ((n + j).choose (2 * j) : ℝ)) := by
  by_cases h : n + 1 < j
  · rw [coef_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n + j + 1 < 2*j by omega),
      Nat.choose_eq_zero_of_lt (show n + j < 2*j by omega)]
    simp
  · have hj : 2 * j ≤ n + j + 1 := by omega
    have hcast : ((n + j + 1 - 2 * j : ℕ) : ℝ) = (n : ℝ) + 1 - j := by
      rw [Nat.cast_sub hj]
      push_cast
      ring
    have hmul := Nat.choose_mul_succ_eq (n + j) (2 * j)
    have hmul' :
        ((n + j).choose (2 * j) : ℝ) * ((n : ℝ) + j + 1) =
          ((n + j + 1).choose (2 * j) : ℝ) * ((n : ℝ) + 1 - j) := by
      have h' := congrArg (fun a : ℕ => (a : ℝ)) hmul
      push_cast at h'
      rw [hcast] at h'
      exact h'
    have hpos : 0 < (n : ℝ) + j + 1 := by positivity
    have hreindex : n + 1 + j = n + j + 1 := by omega
    rw [coef, hreindex]
    push_cast
    field_simp [hpos.ne']
    linear_combination -hmul'

private theorem choose_second_difference (a b : ℕ) :
    (a + 2).choose (b + 2) + a.choose (b + 2) =
      2 * (a + 1).choose (b + 2) + a.choose b := by
  rw [show a + 2 = (a + 1) + 1 by rfl,
    show b + 2 = (b + 1) + 1 by rfl,
    Nat.choose_succ_succ' (a + 1) (b + 1),
    Nat.choose_succ_succ' a b,
    Nat.choose_succ_succ' a (b + 1)]
  omega

theorem coef_step (n j : ℕ) :
    coef (n + 3) (j + 1) + coef (n + 1) (j + 1) =
      2 * coef (n + 2) (j + 1) + 4 * coef (n + 2) j := by
  have h₁ := congrArg (fun a : ℕ => (a : ℝ)) (choose_second_difference (n + j + 2) (2*j))
  have h₂ := congrArg (fun a : ℕ => (a : ℝ)) (choose_second_difference (n + j + 1) (2*j))
  push_cast at h₁ h₂
  change coef ((n + 2) + 1) (j + 1) + coef (n + 1) (j + 1) =
      2 * coef ((n + 1) + 1) (j + 1) + 4 * coef ((n + 1) + 1) j
  simp only [coef_succ_eq, pow_succ,
    show 2 * (j + 1) = 2*j+2 by omega,
    show n + 2 + (j + 1) = (n + j + 1) + 2 by omega,
    show n + (j + 1) = n + j + 1 by omega,
    show n + 1 + (j + 1) = (n + j + 1) + 1 by omega,
    show n + 1 + j = n + j + 1 by omega]
  linear_combination (4 : ℝ)^j * 2 * (h₁ + h₂)

end

end ConstrainedZeta.Hidden.Endpoint
