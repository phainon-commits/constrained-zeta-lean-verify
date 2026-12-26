import Analysis.BinaryBase

/-! Volume II B §5. Coordinate projections and shortest hitting certificates. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Code
open Finset

variable {M X : Type} [AddCommGroup M]

theorem hits_iff_injective {F : M → X → Bit} (h : Binary F) (S : Finset X) :
    Hits F S ↔ Function.Injective (fun (u : M) (x : S) => F u x) := by
  classical
  constructor
  · intro hS u v huv
    by_contra hne
    obtain ⟨x, hx, hnz⟩ := hS (u - v) (sub_ne_zero.mpr hne)
    have heq : F u x = F v x := congrFun huv (⟨x, hx⟩ : S)
    have hadd := h.add (u - v) v x
    rw [sub_add_cancel, heq] at hadd
    exact hnz (add_right_cancel (hadd.symm.trans (zero_add (F v x)).symm))
  · intro hinj u hu
    by_contra! hzero
    apply hu
    apply hinj
    funext x
    exact (hzero x x.property).trans (h.zero x).symm

private theorem bit_eq_one {b : Bit} (hb : b ≠ 0) : b = 1 := by
  have hlt := ZMod.val_lt b
  have hnz : b.val ≠ 0 := fun hz => hb ((ZMod.val_eq_zero b).mp hz)
  have hval : b.val = 1 := by omega
  simpa only [hval, Nat.cast_one] using (ZMod.natCast_zmod_val b).symm

-- Each indispensable coordinate has a message whose projection is its unit vector.
private theorem projection_surjective [DecidableEq X] {F : M → X → Bit} (h : Binary F)
    {S : Finset X} (hS : Hits F S)
    (hmin : ∀ i ∈ S, ¬ Hits F (S.erase i)) :
    Function.Surjective (fun (u : M) (i : S) => F u i) := by
  classical
  have hunit : ∀ i : S, ∃ u, F u i = 1 ∧ ∀ j : S, j ≠ i → F u j = 0 := by
    intro i
    have hmissing := hmin i i.property
    unfold Hits at hmissing
    push Not at hmissing
    obtain ⟨u, hu, hzero⟩ := hmissing
    have honly : ∀ j : S, j ≠ i → F u j = 0 := by
      intro j hji
      exact hzero j (mem_erase.mpr ⟨fun heq => hji (Subtype.ext heq), j.property⟩)
    obtain ⟨x, hx, hnz⟩ := hS u hu
    have heq : (⟨x, hx⟩ : S) = i := by
      by_contra hne
      exact hnz (honly ⟨x, hx⟩ hne)
    have hval : x = (i : X) := congrArg Subtype.val heq
    rw [hval] at hnz
    exact ⟨u, bit_eq_one hnz, honly⟩
  choose w hwone hwzero using hunit
  intro y
  refine ⟨∑ j : S, if y j = 0 then 0 else w j, ?_⟩
  funext i
  let ev : M →+ Bit :=
    { toFun := fun u => F u i
      map_zero' := h.zero i
      map_add' := fun u v => h.add u v i }
  change ev (∑ j : S, if y j = 0 then 0 else w j) = y i
  rw [map_sum, sum_eq_single i]
  · by_cases hy : y i = 0
    · simp [hy]
    · simp [ev, hwone i, bit_eq_one hy]
  · intro j _ hji
    by_cases hy : y j = 0
    · simp [hy]
    · simp [hy, ev, hwzero j i (Ne.symm hji)]
  · simp

theorem shortest_hits [Fintype M] [Fintype X] {F : M → X → Bit} (h : Binary F) {K : ℕ}
    (hK : Fintype.card M = 2^K) : Shortest (Hits F) K := by
  classical
  have hAll : Hits F (univ : Finset X) := by
    apply (hits_iff_injective h _).mpr
    intro u v huv
    apply h.inj
    funext x
    exact congrFun huv ⟨x, mem_univ x⟩
  let family := (univ : Finset (Finset X)).filter (Hits F)
  have hmem (S : Finset X) : S ∈ family ↔ Hits F S := by simp [family]
  obtain ⟨S, hSf, hmin⟩ := exists_min_image family card ⟨univ, (hmem _).mpr hAll⟩
  have hS : Hits F S := (hmem S).mp hSf
  have herase : ∀ i ∈ S, ¬ Hits F (S.erase i) := by
    intro i hi hhit
    exact (not_le_of_gt (card_erase_lt_of_mem hi))
      (hmin (S.erase i) ((hmem _).mpr hhit))
  have hbound (T : Finset X) (hT : Hits F T) : K ≤ T.card := by
    have hle := Fintype.card_le_of_injective _ ((hits_iff_injective h T).mp hT)
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    simpa [hK, Fintype.card_fun, Fintype.card_coe, ZMod.card] using hle
  have hle := Fintype.card_le_of_surjective _ (projection_surjective h hS herase)
  have hcard : S.card ≤ K := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    simpa [hK, Fintype.card_fun, Fintype.card_coe, ZMod.card] using hle
  exact ⟨⟨S, le_antisymm hcard (hbound S hS), hS⟩, hbound⟩

end ConstrainedZeta.Hidden.Code
