import Analysis.EndpointCheb
import Analysis.EndpointCoefficients

/-! Volume II A §3. The positive finite expansion used in A4. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

noncomputable section

open Finset

private def expansionSum (u : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ range m, coef k j * u ^ j

private theorem expansionSum_extend (u : ℝ) (k m : ℕ) (hm : k + 1 ≤ m) :
    expansionSum u k (k + 1) = expansionSum u k m := by
  unfold expansionSum
  refine sum_subset (range_mono hm) ?_
  intro j _ hj
  have hkj : k < j := by
    simp only [mem_range] at hj
    omega
  rw [coef_eq_zero_of_lt hkj, zero_mul]

private theorem expansionSum_step (u : ℝ) (n m : ℕ) :
    expansionSum u (n + 3) (m + 1) + expansionSum u (n + 1) (m + 1) =
      2 * expansionSum u (n + 2) (m + 1) + 4 * u * expansionSum u (n + 2) m := by
  have hshift :
      (∑ j ∈ range m, coef (n + 3) (j + 1) * u ^ (j + 1)) +
        (∑ j ∈ range m, coef (n + 1) (j + 1) * u ^ (j + 1)) =
        2 * (∑ j ∈ range m, coef (n + 2) (j + 1) * u ^ (j + 1)) +
        4 * u * (∑ j ∈ range m, coef (n + 2) j * u ^ j) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    simp only [pow_succ]
    linear_combination (u ^ j * u) * coef_step n j
  simp only [expansionSum, sum_range_succ', pow_zero, mul_one,
    coef_zero (show 0 < n + 1 by omega), coef_zero (show 0 < n + 2 by omega),
    coef_zero (show 0 < n + 3 by omega)]
  linear_combination hshift

private theorem cheb_expand_succ (u : ℝ) : ∀ n,
    cheb (n + 1) (1 + 2 * u) = expansionSum u (n + 1) (n + 2)
  | 0 => by
      norm_num [expansionSum, coef, sum_range_succ, Nat.choose]
  | 1 => by
      norm_num [cheb_add_two, expansionSum, coef, sum_range_succ, Nat.choose]
      ring
  | n + 2 => by
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, cheb_add_two]
      rw [cheb_expand_succ u (n + 1), cheb_expand_succ u n]
      have h := expansionSum_step u n (n + 3)
      rw [← expansionSum_extend u (n + 1) (n + 3 + 1) (by omega),
        ← expansionSum_extend u (n + 2) (n + 3 + 1) (by omega)] at h
      linear_combination -h

/-- The finite power expansion of cheb k at 1 + 2 * u for positive k. -/
theorem cheb_expand {k : ℕ} (hk : 0 < k) (u : ℝ) :
    cheb k (1 + 2 * u) = ∑ j ∈ range (k + 1), coef k j * u ^ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact cheb_expand_succ u n

end

end ConstrainedZeta.Hidden.Endpoint
