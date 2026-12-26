import Analysis.B5Base

/-! Counts of parity classes and singleton patterns in a certificate. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset

@[simp] theorem mem_singles {B : Labels} {H : Labels} :
    H ∈ singles B ↔ ∃ i ∈ B, {i} = H := mem_image

theorem singles_card (B : Labels) : (singles B).card = B.card :=
  card_image_of_injective _ singleton_injective

@[simp] theorem mem_oddPart {S H : Labels} :
    H ∈ oddPart S ↔ H ⊆ S ∧ Odd H.card := by
  simp [oddPart]

@[simp] theorem mem_evenPart {S H : Labels} :
    H ∈ evenPart S ↔ H ⊆ S ∧ Even H.card := by
  simp [evenPart]

private theorem card_parity_insert (x : ℕ) (V : Labels) (hx : x ∉ V)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hflip : ∀ n, P (n + 1) ↔ Q n) :
    ((insert x V).powerset.filter fun H => P H.card).card =
      (V.powerset.filter fun H => P H.card).card +
      (V.powerset.filter fun H => Q H.card).card := by
  have absent : ∀ H ∈ V.powerset, x ∉ H := fun _ h h' => hx (mem_powerset.mp h h')
  have decomp :
      ((insert x V).powerset.filter fun H => P H.card) =
        (V.powerset.filter fun H => P H.card) ∪
          (V.powerset.filter fun H => Q H.card).image (insert x) := by
    ext H
    simp only [mem_filter, powerset_insert, mem_union, mem_image]
    constructor
    · rintro ⟨hV | hI, hP⟩
      · exact Or.inl ⟨hV, hP⟩
      · obtain ⟨T, hT, rfl⟩ := hI
        rw [card_insert_of_notMem (absent T hT), hflip] at hP
        exact Or.inr ⟨T, ⟨hT, hP⟩, rfl⟩
    · rintro (⟨hV, hP⟩ | ⟨T, hT, rfl⟩)
      · exact ⟨Or.inl hV, hP⟩
      · obtain ⟨ht, hQ⟩ := hT
        refine ⟨Or.inr ⟨T, ht, rfl⟩, ?_⟩
        rwa [card_insert_of_notMem (absent T ht), hflip]
  have hdisjoint : Disjoint (V.powerset.filter fun H => P H.card)
      ((V.powerset.filter fun H => Q H.card).image (insert x)) := by
    apply disjoint_left.mpr
    intro H hH hm
    obtain ⟨T, _, rfl⟩ := mem_image.mp hm
    exact absent _ (mem_filter.mp hH).1 (mem_insert_self _ _)
  have hinjective : Set.InjOn (insert x) ((V.powerset.filter fun H => Q H.card) : Set Labels) := by
    intro T hT H hH heq
    have he := congrArg (fun W : Labels => W.erase x) heq
    simpa [absent T (mem_filter.mp hT).1, absent H (mem_filter.mp hH).1] using he
  rw [decomp, card_union_of_disjoint hdisjoint, card_image_of_injOn hinjective]

private theorem parity_total (S : Labels) : (oddPart S).card + (evenPart S).card = 2 ^ S.card := by
  have h : evenPart S = S.powerset.filter (fun H => ¬ Odd H.card) := by
    ext H
    simp [Nat.not_odd_iff_even]
  rw [h, oddPart, card_filter_add_card_filter_not, card_powerset]

private theorem parity_counts {S : Labels} (hs : 0 < S.card) :
    (oddPart S).card = 2 ^ (S.card - 1) ∧
      (evenPart S).card = 2 ^ (S.card - 1) := by
  obtain ⟨x, hx⟩ := card_pos.mp hs
  let V := S.erase x
  have hn : x ∉ V := by simp [V]
  have hinsert : insert x V = S := insert_erase hx
  rw [← hinsert, card_insert_of_notMem hn, Nat.add_sub_cancel]
  constructor
  · rw [oddPart, card_parity_insert x V hn Odd Even (fun _ => Nat.odd_add_one.trans Nat.not_odd_iff_even)]
    exact parity_total V
  · rw [evenPart, card_parity_insert x V hn Even Odd (fun _ => Nat.even_add_one.trans Nat.not_even_iff_odd), add_comm]
    exact parity_total V

theorem odd_count {S : Labels} (hs : 0 < S.card) :
    (oddPart S).card = 2 ^ (S.card - 1) := (parity_counts hs).1

theorem even_count {S : Labels} (hs : 0 < S.card) :
    (evenPart S).card = 2 ^ (S.card - 1) := (parity_counts hs).2

end ConstrainedZeta.Hidden.B5

