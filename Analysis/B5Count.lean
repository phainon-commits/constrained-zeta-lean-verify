import Analysis.B5Base
import Analysis.B5Parity

/-! The support count and the restrictions on projected supports at equality in B5. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset

private theorem singles_mono {A B : Labels} (h : A ⊆ B) : singles A ⊆ singles B :=
  image_subset_image h

private theorem outside_projection {B S H : Labels}
    (h : H ∈ singles (B \ S)) : H ∩ S = ∅ := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact singleton_inter_of_notMem (mem_sdiff.mp hi).2

private theorem empty_not_mem_singles (B : Labels) : ∅ ∉ singles B := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  have hc := congrArg Finset.card hi
  simp at hc

private theorem empty_mem_evenPart (S : Labels) : ∅ ∈ evenPart S := by
  simp [evenPart]

private theorem projection_away {S : Labels} {W X Y : Finset Labels}
    (hCover : Y ⊆ W.image (fun H => H ∩ S))
    (hAvoid : ∀ H ∈ X, H ∩ S ∉ Y) :
    Y ⊆ (W \ X).image (fun H => H ∩ S) := by
  intro T hT
  obtain ⟨H, hH, rfl⟩ := mem_image.mp (hCover hT)
  exact mem_image.mpr ⟨H, mem_sdiff.mpr ⟨hH, fun h => hAvoid H h hT⟩, rfl⟩

private theorem disjoint_count {S : Labels} {W X Y : Finset Labels}
    (hX : X ⊆ W) (hY : Y ⊆ (W \ X).image (fun H => H ∩ S)) :
    X.card + Y.card ≤ W.card := by
  have hBound := (card_le_card hY).trans card_image_le
  have hSplit := card_sdiff_add_card_eq_card hX
  omega

private theorem disjoint_exact {S : Labels} {W X Y : Finset Labels}
    (hX : X ⊆ W) (hY : Y ⊆ (W \ X).image (fun H => H ∩ S))
    (hW : W.card ≤ X.card + Y.card) :
    (W \ X).image (fun H => H ∩ S) = Y ∧
      Set.InjOn (fun H => H ∩ S) ↑(W \ X) := by
  have hDiff : (W \ X).card ≤ Y.card := by
    have hSplit := card_sdiff_add_card_eq_card hX
    omega
  have hImageLe : ((W \ X).image fun H => H ∩ S).card ≤ (W \ X).card :=
    card_image_le
  have hImage := (eq_of_subset_of_card_le hY (hImageLe.trans hDiff)).symm
  refine ⟨hImage, card_image_iff.mp ?_⟩
  exact le_antisymm hImageLe (hDiff.trans (le_of_eq (congrArg Finset.card hImage).symm))

private theorem pow_gap {k n : ℕ} (h : k ≤ n) :
    2 ^ k + (n - k) * 2 ^ k ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hSub : n + 1 - k = n - k + 1 := by omega
    rw [hSub, Nat.add_mul, Nat.one_mul, pow_succ]
    have hp : 2 ^ k ≤ 2 ^ n := by omega
    omega

private theorem base_count {B S : Labels} {k : ℕ}
    (hSB : S ⊆ B) (hk : k + 1 ≤ S.card) :
    cost B.card k ≤ (B \ S).card + 2 ^ (S.card - 1) ∧
      (1 ≤ k → k + 1 < S.card → cost B.card k < (B \ S).card + 2 ^ (S.card - 1)) := by
  have hSplit := card_sdiff_add_card_eq_card hSB
  have hSize := card_le_card hSB
  have hGap := pow_gap (k := k) (n := S.card - 1) (by omega)
  have hPos : 0 < (2 : ℕ) ^ k := by positivity
  have hMulOne := Nat.mul_le_mul_left (S.card - 1 - k) (show 1 ≤ (2 : ℕ) ^ k by omega)
  rw [Nat.mul_one] at hMulOne
  unfold cost
  refine ⟨by omega, ?_⟩
  intro hk1 hStrict
  have hTwo : (2 : ℕ) ≤ 2 ^ k := by
    simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk1)
  have hMulTwo := Nat.mul_le_mul_left (S.card - 1 - k) hTwo
  rw [Nat.mul_comm (S.card - 1 - k) 2, two_mul] at hMulTwo
  omega

private theorem odd_disjoint {B S : Labels} {W : Finset Labels}
    (hOdd : oddPart S ⊆ W.image (fun H => H ∩ S)) :
    oddPart S ⊆ (W \ singles (B \ S)).image (fun H => H ∩ S) := by
  apply projection_away hOdd
  intro H hH
  rw [outside_projection hH]
  simp [oddPart]

private theorem even_count_with_singles {B S : Labels} {W : Finset Labels}
    (hs : 0 < S.card) (hSingles : singles B ⊆ W)
    (hEven : evenPart S ⊆ W.image (fun H => H ∩ S)) :
    B.card + (2 ^ (S.card - 1) - 1) ≤ W.card := by
  have hTarget : (evenPart S).erase ∅ ⊆ (W \ singles B).image (fun H => H ∩ S) := by
    apply projection_away ((erase_subset ∅ _).trans hEven)
    intro H hH hProjection
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    by_cases hi : i ∈ S
    · have hEvenProjection := mem_erase.mp hProjection |>.2
      rw [singleton_inter_of_mem hi] at hEvenProjection
      simp [evenPart] at hEvenProjection
    · exact (mem_erase.mp hProjection).1 (singleton_inter_of_notMem hi)
  have hc := disjoint_count hSingles hTarget
  rwa [singles_card, card_erase_of_mem (empty_mem_evenPart S), even_count hs] at hc

/-- Either parity covering gives the B5 lower bound for a support containing all singletons. -/
theorem cost_le_card {B S : Labels} {W : Finset Labels} {k : ℕ}
    (hSB : S ⊆ B) (hk : k + 1 ≤ S.card) (hSingles : singles B ⊆ W)
    (hCover : oddPart S ⊆ W.image (fun H => H ∩ S) ∨
      evenPart S ⊆ W.image (fun H => H ∩ S)) :
    cost B.card k ≤ W.card := by
  have hs : 0 < S.card := by omega
  have hBase := (base_count hSB hk).1
  rcases hCover with hOdd | hEven
  · have hOutside := (singles_mono (sdiff_subset : B \ S ⊆ B)).trans hSingles
    have hCount := disjoint_count hOutside (odd_disjoint hOdd)
    rw [singles_card, odd_count hs] at hCount
    exact hBase.trans hCount
  · have hCount := even_count_with_singles hs hSingles hEven
    have hSplit := card_sdiff_add_card_eq_card hSB
    omega

/-- For the extremal support at order at least three, the even covering is impossible. -/
theorem not_even_at_cost {B S : Labels} {W : Finset Labels} {k : ℕ}
    (hSB : S ⊆ B) (hk : k + 1 ≤ S.card) (hSingles : singles B ⊆ W)
    (hk3 : 3 ≤ k) (hCost : W.card ≤ cost B.card k) :
    ¬ evenPart S ⊆ W.image (fun H => H ∩ S) := by
  intro hEven
  have hs : 0 < S.card := by omega
  have hBase := (base_count hSB hk).1
  have hCount := even_count_with_singles hs hSingles hEven
  have hSplit := card_sdiff_add_card_eq_card hSB
  omega

/-- At the cost bound, each odd projection has exactly one lift. -/
theorem odd_cover_at_cost {B S : Labels} {W : Finset Labels} {k : ℕ}
    (hSB : S ⊆ B) (hk : k + 1 ≤ S.card) (hSingles : singles B ⊆ W)
    (hOdd : oddPart S ⊆ W.image (fun H => H ∩ S))
    (hk3 : 3 ≤ k) (hCost : W.card ≤ cost B.card k) :
    S.card = k + 1 ∧
      (W \ singles (B \ S)).image (fun H => H ∩ S) = oddPart S ∧
      Set.InjOn (fun H => H ∩ S) ↑(W \ singles (B \ S)) := by
  have hs : 0 < S.card := by omega
  have hOutside := (singles_mono (sdiff_subset : B \ S ⊆ B)).trans hSingles
  have hAway := odd_disjoint (B := B) hOdd
  have hCount := disjoint_count hOutside hAway
  have hBase := base_count hSB hk
  rw [singles_card, odd_count hs] at hCount
  have hSize : S.card = k + 1 := by
    by_contra hNe
    have hStrict := hBase.2 (by omega) (by omega)
    omega
  exact ⟨hSize, disjoint_exact hOutside hAway (by
    rw [singles_card, odd_count hs]
    omega)⟩

/-- A support with the empty mode, all outside singletons and all even projections
has no odd projections at the cost bound. -/
theorem even_cover_at_cost {B S : Labels} {W : Finset Labels} {k : ℕ}
    (hSB : S ⊆ B) (hk : k + 1 ≤ S.card)
    (hOutside : singles (B \ S) ⊆ W) (hEmpty : ∅ ∈ W)
    (hEven : evenPart S ⊆ W.image (fun H => H ∩ S))
    (hCost : W.card ≤ cost B.card k) :
    (1 ≤ k → S.card = k + 1) ∧ ∀ H ∈ W, Even (H ∩ S).card := by
  have hs : 0 < S.card := by omega
  let X := insert ∅ (singles (B \ S))
  let Y := (evenPart S).erase ∅
  have hX : X ⊆ W := insert_subset hEmpty hOutside
  have hXzero : ∀ H ∈ X, H ∩ S = ∅ := by
    intro H hH
    rcases mem_insert.mp hH with rfl | h
    · exact empty_inter S
    · exact outside_projection h
  have hY : Y ⊆ (W \ X).image (fun H => H ∩ S) := by
    apply projection_away ((erase_subset ∅ _).trans hEven)
    intro H hH hProjection
    exact (mem_erase.mp hProjection).1 (hXzero H hH)
  have hXcard : X.card = (B \ S).card + 1 := by
    rw [card_insert_of_notMem (empty_not_mem_singles (B \ S)), singles_card]
  have hYcard : Y.card = 2 ^ (S.card - 1) - 1 := by
    rw [card_erase_of_mem (empty_mem_evenPart S), even_count hs]
  have hBase := base_count hSB hk
  have hPower : 0 < (2 : ℕ) ^ (S.card - 1) := by positivity
  have hW := disjoint_count hX hY
  have hExact := (disjoint_exact hX hY (by omega)).1
  constructor
  · intro hk1
    by_contra hNe
    have hStrict := hBase.2 hk1 (by omega)
    omega
  · intro H hH
    by_cases hHX : H ∈ X
    · simp [hXzero H hHX]
    have hImage : H ∩ S ∈ (W \ X).image (fun H => H ∩ S) :=
      mem_image.mpr ⟨H, mem_sdiff.mpr ⟨hH, hHX⟩, rfl⟩
    rw [hExact] at hImage
    exact (mem_filter.mp (mem_of_mem_erase hImage)).2

end ConstrainedZeta.Hidden.B5