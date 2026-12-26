import Analysis.B6Orders

/-! Volume II, B6. The extremizing perturbation of a singleton reference. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5
noncomputable section

private def adjustment (l k j : ℕ) (ε : ℝ) (H : Labels) : ℝ :=
  (if H.card = 0 then coeff l k j * ε else 0) +
  (if H.card = 1 then -(perturbCost l k j * ε / l) else 0) +
  (if H.card = 2 then 2 * (slope k j * ε) else 0)

private theorem pass_complement (B I : Labels) (p : Law) :
    pass B p I = ∑ H ∈ (B \ I).powerset, p H := by
  have hfilter : (B.powerset.filter fun H => H ∩ I = ∅) = (B \ I).powerset := by
    ext H
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_iff_inter_eq_empty]
  rw [pass, atom, ← sum_filter, hfilter]

private theorem sum_layer (S : Labels) (d : ℕ) (c : ℝ) :
    (∑ H ∈ S.powerset, if H.card = d then c else 0) = (S.card.choose d : ℝ) * c := by
  rw [← sum_filter, ← powersetCard_eq_filter, sum_const, nsmul_eq_mul, card_powersetCard]

private theorem cast_choose_two (n : ℕ) : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h : (n + 1) * n = (n + 1).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq n 1
    have hc : ((n + 1 : ℕ) : ℝ) * (n : ℝ) = ((n + 1).choose 2 : ℝ) * 2 := by
      exact_mod_cast h
    rw [← hc]
    push_cast
    ring

private theorem sum_adjustment {B I : Labels} {k j : ℕ} {ε : ℝ}
    (hI : I ⊆ B) (hl : (B.card : ℝ) ≠ 0) (hk : (k : ℝ) ≠ 0) :
    (∑ H ∈ (B \ I).powerset, adjustment B.card k j ε H) = ε * profile k j I.card := by
  have hc : ((B \ I).card : ℝ) = (B.card : ℝ) - I.card := by
    rw [card_sdiff_of_subset hI, Nat.cast_sub (card_le_card hI)]
  simp only [adjustment, sum_add_distrib, sum_layer, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.choose_one_right]
  rw [← mul_assoc, cast_choose_two, hc]
  unfold perturbCost coeff profile
  field_simp [hl, hk]
  ring

/-- If every singleton can cover its share of the removed mass, the perturbation attains
the all-pass bound and has the prescribed pass difference on every subset. -/
theorem perturb {B : Labels} {p : Law} {J : Finset ℕ} {k j : ℕ} {ε : ℝ}
    (hp : singleRef B p) (ho : Orders J B.card k j) (he : 0 ≤ ε)
    (hbudget : ∀ i ∈ B, perturbCost B.card k j * ε / B.card ≤ p {i}) :
    ∃ q : Law, IsLaw B.powerset q ∧ pass B q B = coeff B.card k j * ε ∧
      ∀ I ⊆ B, pass B q I - pass B p I = ε * profile k j I.card := by
  have hkNat : 0 < k := (ho.range k ho.top).1
  have hk : 0 < (k : ℝ) := by exact_mod_cast hkNat
  have hl : 0 < (B.card : ℝ) := by
    exact_mod_cast hkNat.trans_le (ho.range k ho.top).2
  have hs := ho.slope_pos.le
  have hc := ho.coeff_pos.le
  let q : Law := fun H => p H + adjustment B.card k j ε H
  have hpass : ∀ I ⊆ B, pass B q I - pass B p I = ε * profile k j I.card := by
    intro I hI
    rw [pass_complement B I q, pass_complement B I p]
    simp only [q, sum_add_distrib, add_sub_cancel_left]
    exact sum_adjustment hI hl.ne' hk.ne'
  refine ⟨q, ⟨?_, ?_⟩, ?_, hpass⟩
  · intro H hH
    have hpH := hp.1.1 H hH
    change 0 ≤ p H + adjustment B.card k j ε H
    by_cases h1 : H.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      have hmem : i ∈ B := singleton_subset_iff.mp (mem_powerset.mp hH)
      simpa [adjustment, ← sub_eq_add_neg, sub_nonneg] using hbudget i hmem
    · have hadj : 0 ≤ adjustment B.card k j ε H := by
        simp only [adjustment, if_neg h1, add_zero]
        exact add_nonneg (by split <;> positivity) (by split <;> positivity)
      exact add_nonneg hpH hadj
  · have hz := hpass ∅ (empty_subset _)
    rw [pass_empty hp.1, pass_complement] at hz
    simp [profile] at hz
    linarith
  · have hp0 : p ∅ = 0 := by
      apply le_antisymm _ (hp.1.1 ∅ (mem_powerset.mpr (empty_subset _)))
      apply le_of_not_gt
      intro hpos
      have h := hp.2 ∅ (mem_support.mpr ⟨empty_subset _, hpos⟩)
      simp at h
    simp [pass_full, q, hp0, adjustment]

end
end ConstrainedZeta.Hidden.B6