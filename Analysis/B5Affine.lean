import Analysis.B5Base

/-! Rigidity of the affine slice at equality in Volume II, B5. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset

theorem affine_eq_zero {S : Labels} {h : Labels → ℝ} {b α : ℝ} {c : ℕ → ℝ}
    (hcard : 4 ≤ S.card) (_hα : 0 < α)
    (haff : ∀ U ⊆ S, h U = b + ∑ i ∈ U, c i)
    (hsingle : ∀ i ∈ S, h {i} ≤ 0)
    (heven : ∀ U ⊆ S, U.Nonempty → Even U.card → 0 ≤ h U ∧ h U ≤ α)
    (hodd : ∀ U ⊆ S, Odd U.card → h U ≤ 0 ∨ α ≤ h U) :
    ∀ U ⊆ S, h U = 0 := by
  have hinsert {i : ℕ} {U : Labels} (hi : i ∈ S) (hU : U ⊆ S) (hnot : i ∉ U) :
      h (insert i U) = h U + c i := by
    rw [haff _ (insert_subset hi hU), haff _ hU, sum_insert hnot]
    ring
  have hpair {U : Labels} (hU : U ⊆ S) (hUc : U.card = 2) : 0 ≤ h U :=
    (heven U hU (card_pos.mp (by omega)) (by rw [hUc]; decide)).1
  have hsingleAff {i : ℕ} (hi : i ∈ S) : h {i} = b + c i := by
    rw [haff _ (singleton_subset_iff.mpr hi), sum_singleton]
  have hcNonneg (i : ℕ) (hi : i ∈ S) : 0 ≤ c i := by
    have herase := card_erase_of_mem hi
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
    have hji := (mem_erase.mp hj).1
    have hjS := (mem_erase.mp hj).2
    have hij : i ∉ ({j} : Labels) := by simpa only [mem_singleton] using hji.symm
    have hsub : ({j} : Labels) ⊆ S := singleton_subset_iff.mpr hjS
    have htwo : (insert i ({j} : Labels)).card = 2 := by
      rw [card_insert_of_notMem hij, card_singleton]
    have := hpair (insert_subset hi hsub) htwo
    rw [hinsert hi hsub hij] at this
    linarith [hsingle j hjS]
  have htriple (T : Labels) (hT : T ⊆ S) (hTc : T.card = 3) (i : ℕ) (hi : i ∈ T) :
      h T = h (T.erase i) + c i ∧ 0 ≤ h (T.erase i) := by
    have hsub : T.erase i ⊆ S := (erase_subset i T).trans hT
    have herase := card_erase_of_mem hi
    refine ⟨?_, hpair hsub (by omega)⟩
    simpa only [insert_erase hi] using hinsert (hT hi) hsub (notMem_erase i T)
  have hc (i : ℕ) (hi : i ∈ S) : c i = 0 := by
    by_cases hex : ∃ T ⊆ S, T.card = 3 ∧ h T = 0
    · obtain ⟨T, hT, hTc, hT0⟩ := hex
      have hzero (j : ℕ) (hj : j ∈ T) : c j = 0 := by
        obtain ⟨heq, hge⟩ := htriple T hT hTc j hj
        linarith [hcNonneg j (hT hj)]
      have hb : b = 0 := by
        have hsum : ∑ j ∈ T, c j = 0 := sum_eq_zero hzero
        rw [haff T hT, hsum, add_zero] at hT0
        exact hT0
      linarith [hsingle i hi, hsingleAff hi, hcNonneg i hi]
    · have herase := card_erase_of_mem hi
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show 3 ≤ (S.erase i).card by omega)
      have hTS := hT.trans (erase_subset i S)
      have hiT : i ∉ T := fun h => (notMem_erase i S) (hT h)
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨heq, hge⟩ := htriple T hTS hTc j hj
      have hlarge : α ≤ h T := by
        rcases hodd T hTS (by rw [hTc]; decide) with hle | hle
        · exact (hex ⟨T, hTS, hTc, by linarith [hcNonneg j (hTS hj)]⟩).elim
        · exact hle
      have hfour : (insert i T).card = 4 := by rw [card_insert_of_notMem hiT, hTc]
      have hupper := (heven (insert i T) (insert_subset hi hTS)
        ⟨i, mem_insert_self i T⟩ (by rw [hfour]; decide)).2
      rw [hinsert hi hTS hiT] at hupper
      linarith [hcNonneg i hi]
  have hconstant (U : Labels) (hU : U ⊆ S) : h U = b := by
    have hsum : ∑ i ∈ U, c i = 0 := sum_eq_zero (fun i hi => hc i (hU hi))
    rw [haff U hU, hsum, add_zero]
  obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hb : b = 0 := by
    have hlo := hpair hP hPc
    have hhi := hsingle i hi
    rw [hconstant _ hP] at hlo
    rw [hconstant _ (singleton_subset_iff.mpr hi)] at hhi
    exact le_antisymm hhi hlo
  intro U hU
  exact (hconstant U hU).trans hb

end ConstrainedZeta.Hidden.B5
