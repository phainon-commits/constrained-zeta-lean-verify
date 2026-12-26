import Analysis.B6Base
import Analysis.HiddenCancellation

/-! Volume II, B6. Counting disjoint test sets gives the average pass moments. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5
noncomputable section

private theorem sum_disjoint_tests {B H : Labels} {r : ℕ} (hH : H ⊆ B) (m : ℝ) :
    (∑ I ∈ B.powersetCard r, if H ∩ I = ∅ then m else 0) =
      ((B.card - H.card).choose r : ℝ) * m := by
  classical
  have hfilter : ((B.powersetCard r).filter fun I => H ∩ I = ∅) =
      (B \ H).powersetCard r := by
    ext I
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_iff_inter_eq_empty]
    rw [inter_comm I H]
    tauto
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, card_powersetCard,
    card_sdiff_of_subset hH]

/-- At each failure pattern, average over all test sets of the specified size. -/
theorem avg_eq_sum_choose {B : Labels} {p : Law} {r : ℕ} (hr : r ≤ B.card) :
    avg B p r = ∑ H ∈ B.powerset,
      ((B.card - r).choose H.card : ℝ) * (p H / (B.card.choose H.card : ℝ)) := by
  classical
  unfold avg pass atom
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro H hH
  have hsub := mem_powerset.mp hH
  have hcard := card_le_card hsub
  have hr' : (B.card.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have hw' : (B.card.choose H.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hcard).ne'
  have hchoose := congrArg (Nat.cast : ℕ → ℝ)
    (choose_complement_mul (show B.card - r ≤ B.card by omega) hcard)
  push_cast at hchoose
  rw [show B.card - (B.card - r) = r by omega, Nat.choose_symm hr] at hchoose
  rw [sum_disjoint_tests hsub]
  field_simp
  have hmul := congrArg (fun x : ℝ => p H * x) hchoose
  linarith only [hmul]

theorem avg_zero {B : Labels} {p : Law} (hp : IsLaw B.powerset p) : avg B p 0 = 1 := by
  simpa [avg, pass, atom, powersetCard_zero] using hp.2

theorem avg_full (B : Labels) (p : Law) : avg B p B.card = pass B p B := by
  simp [avg, powersetCard_self]

theorem avg_single {B : Labels} {p : Law} (hp : singleRef B p) {r : ℕ} (hr : r ≤ B.card) :
    avg B p r = 1 - (r : ℝ) / B.card := by
  by_cases hr0 : r = 0
  · simp [hr0, avg_zero hp.1]
  have hpos : 0 < B.card := by omega
  have hB : (B.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [avg_eq_sum_choose hr]
  calc
    _ = ∑ H ∈ B.powerset, (((B.card - r : ℕ) : ℝ) / B.card) * p H := by
      apply sum_congr rfl
      intro H hH
      by_cases hz : p H = 0
      · simp [hz]
      · have hn := hp.1.1 H hH
        have hs : H ∈ support B p := mem_filter.mpr ⟨hH, lt_of_le_of_ne hn (Ne.symm hz)⟩
        rw [hp.2 H hs, Nat.choose_one_right, Nat.choose_one_right]
        ring
    _ = _ := by
      rw [← mul_sum, hp.1.2, mul_one, Nat.cast_sub hr]
      field_simp

private theorem choose_third_nonpos (n w : ℕ) :
    (n.choose w : ℝ) - 3 * ((n + 1).choose w : ℝ) + 3 * ((n + 2).choose w : ℝ) -
      ((n + 3).choose w : ℝ) ≤ 0 := by
  rcases w with _ | _ | _ | w
  all_goals simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_one]
  all_goals linarith only []

theorem avg_third {B : Labels} {p : Law} (hp : IsLaw B.powerset p) : Third B.card (avg B p) := by
  intro r hr
  rw [avg_eq_sum_choose hr, avg_eq_sum_choose (show r + 2 ≤ B.card by omega),
    avg_eq_sum_choose (show r + 1 ≤ B.card by omega),
    avg_eq_sum_choose (show r ≤ B.card by omega)]
  let n := B.card - (r + 3)
  rw [show B.card - (r + 2) = n + 1 by dsimp [n]; omega,
    show B.card - (r + 1) = n + 2 by dsimp [n]; omega,
    show B.card - r = n + 3 by dsimp [n]; omega]
  calc
    _ = ∑ H ∈ B.powerset,
        ((n.choose H.card : ℝ) - 3 * ((n + 1).choose H.card : ℝ) +
          3 * ((n + 2).choose H.card : ℝ) - ((n + 3).choose H.card : ℝ)) *
          (p H / (B.card.choose H.card : ℝ)) := by
      simp only [sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rfl
    _ ≤ 0 := sum_nonpos fun H hH =>
      mul_nonpos_of_nonpos_of_nonneg (choose_third_nonpos n H.card)
        (div_nonneg (hp.1 H hH) (by positivity))

end
end ConstrainedZeta.Hidden.B6
