import Analysis.HiddenModel

/-! Volume 2B §1. Support and hitting sets of the two probability laws. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

private theorem choose_lt_succ {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    n.choose k < n.choose (k + 1) := by
  have h : n.choose k * (k + 1) < n.choose (k + 1) * (k + 1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  exact Nat.lt_of_mul_lt_mul_right h

private theorem choose_lt_of_lt_on_left {n a k : ℕ} (hak : a < k) (hk : 2 * k ≤ n) :
    n.choose a < n.choose k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases lt_or_eq_of_le (show a ≤ k by omega) with hlt | rfl
    · exact (ih hlt (by omega)).trans (choose_lt_succ hk)
    · exact choose_lt_succ hk

private theorem choose_endpoint {b r j : ℕ} (hb : r ≤ b) (h : j = 0 ∨ j = r) :
    (2*b-r).choose (b-j) = (2*b-r).choose b := by
  rcases h with h0 | h1
  · simp [h0]
  · rw [h1]
    have he : 2*b-r - b = b-r := by omega
    rw [← he, Nat.choose_symm (show b ≤ 2*b-r by omega)]

private theorem choose_interior {b r j : ℕ} (hb : r ≤ b) (h0 : 0 < j) (hr : j < r) :
    (2*b-r).choose b < (2*b-r).choose (b-j) := by
  let n := 2*b-r
  let a := b-r
  let k := b-j
  have hnb : b ≤ n := by dsimp [n]; omega
  have hka : a < k := by dsimp [a, k]; omega
  have hnk : k ≤ n := by dsimp [n, k]; omega
  have hnk' : a < n-k := by dsimp [n, a, k]; omega
  have hba : n.choose b = n.choose a := by
    have he : n-b = a := by dsimp [n, a]; omega
    rw [← he, Nat.choose_symm hnb]
  change n.choose b < n.choose k
  rw [hba]
  by_cases h : 2*k ≤ n
  · exact choose_lt_of_lt_on_left hka h
  · rw [← Nat.choose_symm hnk]
    exact choose_lt_of_lt_on_left hnk' (by omega)

theorem long_pos (b : ℕ) (H : Labels) : 0 < longMass b H := by
  have hd : 0 < ((2*b).choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b ≤ 2*b by omega)
  exact div_pos zero_lt_one hd

theorem short_nonneg {R H : Labels} {b r : ℕ}
    (hb : r ≤ b) (hR : R.card = r) : 0 ≤ shortMass b r R H := by
  let j := (H ∩ R).card
  have hj : j ≤ r := hR ▸ card_le_card inter_subset_right
  have hd : 0 < ((2*b-r).choose (b-j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b-j ≤ 2*b-r by omega)
  have hbound : ((2*b-r).choose b : ℝ) ≤ ((2*b-r).choose (b-j) : ℝ) := by
    by_cases he : j = 0 ∨ j = r
    · exact_mod_cast (choose_endpoint hb he).ge
    · exact_mod_cast (choose_interior hb (show 0 < j by omega) (show j < r by omega)).le
  change 0 ≤ (1 - correction b r j) / ((2*b).choose b : ℝ)
  apply div_nonneg _ (by positivity)
  unfold correction
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow, one_mul]
    exact sub_nonneg.mpr ((div_le_one hd).mpr hbound)
  · rw [ho.neg_one_pow, neg_one_mul]
    exact sub_nonneg.mpr ((div_le_one hd).mpr ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans hd.le))

theorem short_pos_iff {R H : Labels} {b r : ℕ} (hr : 2 ≤ r)
    (hb : r ≤ b) (hR : R.card = r) :
    0 < shortMass b r R H ↔
      0 < (H ∩ R).card ∧ ((H ∩ R).card < r ∨ Odd r) := by
  let j := (H ∩ R).card
  have hj : j ≤ r := hR ▸ card_le_card inter_subset_right
  have hd : 0 < ((2*b-r).choose (b-j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b-j ≤ 2*b-r by omega)
  have htotal : 0 < ((2*b).choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b ≤ 2*b by omega)
  change 0 < (1 - correction b r j) / ((2*b).choose b : ℝ) ↔
    0 < j ∧ (j < r ∨ Odd r)
  rw [div_pos_iff_of_pos_right htotal, sub_pos]
  unfold correction
  by_cases h0 : j = 0
  · simp [h0, div_self (show ((2*b-r).choose b : ℝ) ≠ 0 by simpa [h0] using hd.ne')]
  by_cases he : j = r
  · have hd' : ((2*b-r).choose (b-j) : ℝ) = ((2*b-r).choose b : ℝ) := by
      exact_mod_cast choose_endpoint hb (Or.inr he)
    rw [hd', mul_div_cancel_right₀ _ (hd' ▸ hd.ne'), he]
    rcases Nat.even_or_odd r with hrE | hrO
    · simp [hrE.neg_one_pow, Nat.not_odd_iff_even.mpr hrE]
    · simp [hrO.neg_one_pow, hrO, show 0 < r by omega]
  have hi : j < r := by omega
  simp only [show 0 < j by omega, hi, true_or, and_self, iff_true]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow, one_mul]
    exact (div_lt_one hd).mpr (by exact_mod_cast choose_interior hb (show 0 < j by omega) hi)
  · rw [ho.neg_one_pow, neg_one_mul]
    exact (div_lt_one hd).mpr ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt hd)

private theorem subset_sdiff_of_disjoint {U S H : Labels}
    (hH : H ⊆ U) (h : Disjoint S H) : H ⊆ U \ S := by
  intro x hx
  exact mem_sdiff.mpr ⟨hH hx, fun hs => Finset.disjoint_left.mp h hs hx⟩

theorem long_hits_iff {U S : Labels} {b : ℕ} (hu : U.card = 2*b)
    (hS : S ⊆ U) : Hits U b (longMass b) S ↔ b < S.card := by
  have hc : (U \ S).card = 2*b-S.card := by rw [card_sdiff_of_subset hS, hu]
  constructor
  · intro hh
    by_contra! hs
    obtain ⟨H, hH, hHb⟩ := exists_subset_card_eq
      (show b ≤ (U \ S).card by omega)
    exact hh H (mem_powersetCard.mpr ⟨hH.trans sdiff_subset, hHb⟩)
      (long_pos b H) (Finset.disjoint_left.mpr fun x hx hxh => (mem_sdiff.mp (hH hxh)).2 hx)
  · intro hs H hH _ hdisj
    obtain ⟨hHU, hHb⟩ := mem_powersetCard.mp hH
    have hbound := card_le_card (subset_sdiff_of_disjoint hHU hdisj)
    rw [hHb, hc] at hbound
    have hSU := card_le_card hS
    omega

private theorem positive_block_of_subset_erase {U R S : Labels} {b r x y : ℕ}
    (hr : 2 ≤ r) (hb : r ≤ b) (hR : R.card = r)
    (hxR : x ∈ R) (hyR : y ∈ R) (hx : x ∈ (U \ S).erase y)
    (hcard : b ≤ ((U \ S).erase y).card) :
    ∃ H ∈ U.powersetCard b, 0 < shortMass b r R H ∧ Disjoint S H := by
  obtain ⟨H, hxH, hH, hHb⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hx) (show ({x} : Labels).card ≤ b by simp; omega) hcard
  have hHC : H ⊆ U \ S := hH.trans (erase_subset _ _)
  have hx' : x ∈ H := hxH (mem_singleton_self _)
  have hy' : y ∉ H := fun hy => notMem_erase _ _ (hH hy)
  refine ⟨H, mem_powersetCard.mpr ⟨hHC.trans sdiff_subset, hHb⟩,
    (short_pos_iff hr hb hR).mpr ⟨card_pos.mpr ⟨x, mem_inter.mpr ⟨hx', hxR⟩⟩, Or.inl ?_⟩,
    Finset.disjoint_left.mpr fun z hz hzH => (mem_sdiff.mp (hHC hzH)).2 hz⟩
  rw [← hR]
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, fun h => hy' (mem_inter.mp (h.symm ▸ hyR)).1⟩

theorem short_hits_iff {U R S : Labels} {b r : ℕ} (hu : U.card = 2*b)
    (hr : 2 ≤ r) (hb : r ≤ b) (hR : R ∈ U.powersetCard r) (hS : S ⊆ U) :
    Hits U b (shortMass b r R) S ↔ Win b r R S := by
  obtain ⟨hRU, hRc⟩ := mem_powersetCard.mp hR
  have hc : (U \ S).card = 2*b-S.card := by rw [card_sdiff_of_subset hS, hu]
  constructor
  · intro hh
    by_contra hw
    have hSle : S.card ≤ b := Nat.le_of_not_gt fun h => hw (Or.inl h)
    obtain ⟨x, hxR, hxS⟩ := Finset.not_subset.mp (fun h => hw (Or.inr (Or.inl h)))
    have hx : x ∈ U \ S := mem_sdiff.mpr ⟨hRU hxR, hxS⟩
    have hsize : b ≤ (U \ S).card := by omega
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨y, hyR, hxy, hsize'⟩ :
          ∃ y ∈ R, x ≠ y ∧ b ≤ ((U \ S).erase y).card := by
        by_cases hd : Disjoint S R
        · have hs : S.card < b := lt_of_le_of_ne hSle
            (fun h => hw (Or.inr (Or.inr ⟨h, he, hd⟩)))
          obtain ⟨y, hyR, hyx⟩ := exists_mem_notMem_of_card_lt_card
            (show ({x} : Labels).card < R.card by simp; omega)
          refine ⟨y, hyR, (by simpa [eq_comm] using hyx), ?_⟩
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨hRU hyR, fun h => Finset.disjoint_left.mp hd h hyR⟩)]
          omega
        · obtain ⟨y, hyS, hyR⟩ := Finset.not_disjoint_iff.mp hd
          refine ⟨y, hyR, fun h => hxS (h.symm ▸ hyS), ?_⟩
          rw [erase_eq_of_notMem (fun hyC => (mem_sdiff.mp hyC).2 hyS)]
          exact hsize
      obtain ⟨H, hH, hpos, hd⟩ := positive_block_of_subset_erase hr hb hRc hxR hyR
        (mem_erase.mpr ⟨hxy, hx⟩) hsize'
      exact hh H hH hpos hd
    · obtain ⟨H, hxH, hH, hHb⟩ := exists_subsuperset_card_eq
        (singleton_subset_iff.mpr hx) (show ({x} : Labels).card ≤ b by simp; omega) hsize
      have hi : 0 < (H ∩ R).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxH (mem_singleton_self _), hxR⟩⟩
      exact hh H (mem_powersetCard.mpr ⟨hH.trans sdiff_subset, hHb⟩)
        ((short_pos_iff hr hb hRc).mpr ⟨hi, Or.inr ho⟩)
        (Finset.disjoint_left.mpr fun z hz hzH => (mem_sdiff.mp (hH hzH)).2 hz)
  · rintro (hSgt | hRS | ⟨hSb, hrE, hdSR⟩) H hH hpos hd
    · exact (long_hits_iff hu hS).mpr hSgt H hH (long_pos b H) hd
    · obtain ⟨x, hx⟩ := card_pos.mp ((short_pos_iff hr hb hRc).mp hpos).1
      exact Finset.disjoint_left.mp hd (hRS (mem_inter.mp hx).2) (mem_inter.mp hx).1
    · obtain ⟨hHU, hHb⟩ := mem_powersetCard.mp hH
      have hHC : H = U \ S := eq_of_subset_of_card_le (subset_sdiff_of_disjoint hHU hd) (by omega)
      have hRU' : R ⊆ H := hHC ▸ subset_sdiff_of_disjoint hRU hdSR
      have hi := ((short_pos_iff hr hb hRc).mp hpos).2
      rw [inter_eq_right.mpr hRU', hRc] at hi
      exact hi.elim (lt_irrefl r) (Nat.not_odd_iff_even.mpr hrE)

theorem shortest_long {U : Labels} {b : ℕ} (hu : U.card = 2*b) (hb : 1 ≤ b) :
    Shortest U b (longMass b) (b+1) := by
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show b+1 ≤ U.card by omega)
  exact ⟨⟨S, hS, hSc, (long_hits_iff hu hS).mpr (by omega)⟩,
    fun _ hT hhit => (long_hits_iff hu hT).mp hhit⟩

theorem shortest_short {U R : Labels} {b r : ℕ} (hu : U.card = 2*b)
    (hr : 2 ≤ r) (hb : r ≤ b) (hR : R ∈ U.powersetCard r) :
    Shortest U b (shortMass b r R) r := by
  obtain ⟨hRU, hRc⟩ := mem_powersetCard.mp hR
  refine ⟨⟨R, hRU, hRc, (short_hits_iff hu hr hb hR hRU).mpr (Or.inr (Or.inl Subset.rfl))⟩, ?_⟩
  intro S hS hh
  rcases (short_hits_iff hu hr hb hR hS).mp hh with hgt | hsub | ⟨hcard, _, _⟩
  · omega
  · rw [← hRc]
    exact card_le_card hsub
  · omega

end
end ConstrainedZeta.Hidden
