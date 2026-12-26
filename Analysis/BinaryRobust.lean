import Analysis.BinaryBase
import Mathlib.Logic.Equiv.Fintype

/-! Volume II B §5. Minimum distance determines the size of a certificate
that hits every nonzero codeword under all coordinate permutations. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Code
open Finset
noncomputable section

variable {M X : Type} [Fintype X]

private def zeroCoordinates (F : M → X → Bit) (u : M) : Finset X :=
  univ.filter fun x => F u x = 0

private theorem mem_zeroCoordinates {F : M → X → Bit} {u : M} {x : X} :
    x ∈ zeroCoordinates F u ↔ F u x = 0 := by
  simp [zeroCoordinates]

private theorem card_zeroCoordinates (F : M → X → Bit) (u : M) :
    (zeroCoordinates F u).card = Fintype.card X - weight F u := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => F u x ≠ 0)
  simp only [not_ne_iff, card_univ] at h
  change weight F u + (zeroCoordinates F u).card = Fintype.card X at h
  omega

variable [AddCommGroup M]

theorem robust_iff {F : M → X → Bit} {D : ℕ} (h : MinWeight F D) (S : Finset X) :
    Robust F S ↔ Fintype.card X - D + 1 ≤ S.card := by
  classical
  constructor
  · intro hrobust
    by_contra! hsmall
    obtain ⟨u, hu, hweight⟩ := h.2
    have hsize : S.card ≤ (zeroCoordinates F u).card := by
      rw [card_zeroCoordinates, hweight]
      omega
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hsize
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T hcard.symm
    obtain ⟨x, hx, hnonzero⟩ := hrobust σ u hu
    have hmem : σ x ∈ T := by
      rw [← hσ]
      exact mem_map.mpr ⟨x, hx, rfl⟩
    exact hnonzero (mem_zeroCoordinates.mp (hT hmem))
  · intro hlarge σ u hu
    by_contra! hmiss
    have hsub : S.map σ.toEmbedding ⊆ zeroCoordinates F u := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_zeroCoordinates.mpr (hmiss y hy)
    have hcard := card_le_card hsub
    rw [card_map, card_zeroCoordinates] at hcard
    have hweight := h.1 u hu
    omega

theorem shortest_robust {F : M → X → Bit} {D : ℕ} (hf : Binary F) (h : MinWeight F D) :
    Shortest (Robust F) (Fintype.card X - D + 1) := by
  classical
  obtain ⟨u, hu, hweight⟩ := h.2
  have hD : 0 < D := by
    by_contra! hz
    apply hu (hf.inj ?_)
    funext x
    rw [hf.zero]
    by_contra hx
    have hpos : 0 < weight F u := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    omega
  have hN : D ≤ Fintype.card X := by
    rw [← hweight, weight, ← card_univ (α := X)]
    exact card_le_card (filter_subset _ _)
  have hn : Fintype.card X - D + 1 ≤ (univ : Finset X).card := by
    rw [card_univ]
    omega
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq hn
  exact ⟨⟨S, hS, (robust_iff h S).mpr hS.ge⟩, fun T => (robust_iff h T).mp⟩

end
end ConstrainedZeta.Hidden.Code
