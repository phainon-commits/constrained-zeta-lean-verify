import Analysis.HiddenModel
import Mathlib.Tactic.Tauto

/-! Volume 2B §1. Count extensions of a prescribed selection of hidden labels
by counting the external labels omitted from the block. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open Finset

noncomputable section

private theorem card_extensions
    (U R T B : Finset ℕ) (b : ℕ)
    (hR : R ⊆ U) (hT : T ⊆ U) (hBR : B ⊆ R) (hTB : T ∩ R ⊆ B)
    (hBb : B.card ≤ b) (hb : b ≤ (U \ R).card) :
    ((U.powersetCard b).filter fun H => T ⊆ H ∧ H ∩ R = B).card =
      Nat.choose ((U \ R).card - (T \ R).card) ((U \ R).card - (b - B.card)) := by
  have hE : T \ R ⊆ U \ R := sdiff_subset_sdiff_left R hT
  rw [← card_sdiff_of_subset hE, ← card_powersetCard]
  refine card_bij' (fun H _ => (U \ R) \ H) (fun K _ => B ∪ ((U \ R) \ K)) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hH, hTH, hHB⟩ := mem_filter.mp hH
    obtain ⟨hHU, hHcard⟩ := mem_powersetCard.mp hH
    have hHR : H \ R ⊆ U \ R := sdiff_subset_sdiff_left R hHU
    have hEq : (U \ R) \ H = (U \ R) \ (H \ R) := by
      ext x
      simp only [mem_sdiff]
      tauto
    have hSplit := card_sdiff_add_card_inter H R
    rw [hHB, hHcard] at hSplit
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hx, hNot⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hx, fun hxT => hNot (hTH (mem_sdiff.mp hxT).1)⟩
    · rw [hEq, card_sdiff_of_subset hHR]
      omega
  · intro K hK
    obtain ⟨hK, hKcard⟩ := mem_powersetCard.mp hK
    have hKU : K ⊆ U \ R := hK.trans sdiff_subset
    have hDisj : Disjoint B ((U \ R) \ K) := by
      refine disjoint_left.mpr ?_
      intro x hxB hx
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (hBR hxB)
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact union_subset (hBR.trans hR) (sdiff_subset.trans sdiff_subset)
    · rw [card_union_of_disjoint hDisj, card_sdiff_of_subset hKU, hKcard]
      omega
    · intro x hxT
      by_cases hxR : x ∈ R
      · exact mem_union_left _ (hTB (mem_inter.mpr ⟨hxT, hxR⟩))
      · apply mem_union_right
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hT hxT, hxR⟩, ?_⟩
        intro hxK
        exact (mem_sdiff.mp (hK hxK)).2 (mem_sdiff.mpr ⟨hxT, hxR⟩)
    · ext x
      have hxBR : x ∈ B → x ∈ R := fun hx => hBR hx
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
  · intro H hH
    obtain ⟨hH, _, hHB⟩ := mem_filter.mp hH
    have hHU := (mem_powersetCard.mp hH).1
    ext x
    have hxHU : x ∈ H → x ∈ U := fun hx => hHU hx
    have hxB := Iff.of_eq (congrArg (fun S : Finset ℕ => x ∈ S) hHB)
    simp only [mem_inter] at hxB
    simp only [mem_sdiff, mem_union]
    tauto
  · intro K hK
    have hKU : K ⊆ U \ R := (mem_powersetCard.mp hK).1.trans sdiff_subset
    ext x
    have hxBR : x ∈ B → x ∈ R := fun hx => hBR hx
    have hxKU := fun (hx : x ∈ K) => mem_sdiff.mp (hKU hx)
    simp only [mem_sdiff, mem_union]
    tauto

/-- Group blocks containing T by their extra hidden labels A. The bottom
binomial argument counts omitted external labels, so impossible extensions
contribute zero even when natural subtraction would erase a deficit. -/
theorem sum_powersetCard_contains_inter_card
    (U R T : Finset ℕ) (b : ℕ)
    (hR : R ⊆ U) (hT : T ⊆ U) (hr : R.card ≤ b) (hb : b ≤ (U \ R).card)
    (F : ℕ → ℝ) :
    (∑ H ∈ U.powersetCard b, if T ⊆ H then F (H ∩ R).card else 0) =
      ∑ A ∈ (R \ T).powerset,
        (Nat.choose ((U \ R).card - (T \ R).card)
          ((U \ R).card - (b - ((T ∩ R).card + A.card))) : ℝ) *
        F ((T ∩ R).card + A.card) := by
  classical
  rw [← sum_filter]
  let D := (U.powersetCard b).filter (T ⊆ ·)
  let extra := fun H : Finset ℕ => (H ∩ R) \ T
  have hMap : ∀ H ∈ D, extra H ∈ (R \ T).powerset := by
    intro H _
    exact mem_powerset.mpr (sdiff_subset_sdiff_left T inter_subset_right)
  change (∑ H ∈ D, F (H ∩ R).card) = _
  rw [← sum_fiberwise_of_maps_to hMap (fun H => F (H ∩ R).card)]
  apply sum_congr rfl
  intro A hA
  have hA := mem_powerset.mp hA
  let B := (T ∩ R) ∪ A
  have hBR : B ⊆ R := union_subset inter_subset_right (hA.trans sdiff_subset)
  have hTB : T ∩ R ⊆ B := subset_union_left
  have hBcard : B.card = (T ∩ R).card + A.card := by
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun x hxT hxA =>
      (mem_sdiff.mp (hA hxA)).2 (mem_inter.mp hxT).1
  have hFiber : D.filter (extra · = A) =
      (U.powersetCard b).filter (fun H => T ⊆ H ∧ H ∩ R = B) := by
    ext H
    simp only [D, extra, mem_filter, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun hTH => ?_
    have hInt : (H ∩ R) ∩ T = T ∩ R := by
      ext x
      have hxTH : x ∈ T → x ∈ H := fun hx => hTH hx
      simp only [mem_inter]
      tauto
    constructor
    · intro hHA
      rw [← sdiff_union_inter (H ∩ R) T, hHA, hInt, union_comm]
    · intro hHB
      rw [hHB]
      ext x
      have hxAT := fun (hx : x ∈ A) => (mem_sdiff.mp (hA hx)).2
      simp only [B, mem_sdiff, mem_union, mem_inter]
      tauto
  rw [hFiber]
  calc
    _ = ∑ _H ∈ (U.powersetCard b).filter (fun H => T ⊆ H ∧ H ∩ R = B),
        F B.card := by
      apply sum_congr rfl
      intro H hH
      rw [(mem_filter.mp hH).2.2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_extensions U R T B b hR hT hBR hTB
        ((card_le_card hBR).trans hr) hb, hBcard]

end

end ConstrainedZeta.Hidden

