import Analysis.B5Atoms

/-! Binary splitting gives inversion directly in pass coordinates. On a minimal
discrepancy the signed difference is constant. One order lower it is affine. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {B S I T : Labels} {p q : Law} {k i : ℕ}

def signedDiff (B : Labels) (p q : Law) (S T : Labels) : ℝ :=
  (-1 : ℝ)^T.card * (atom B q S T - atom B p S T)

theorem signed_empty (B S : Labels) (p q : Law) :
    signedDiff B p q S ∅ = pass B q S - pass B p S := by
  simp [signedDiff,pass]

theorem signed_insert (hi : i ∈ S) (ht : T ⊆ S) (hn : i ∉ T) (B : Labels) (p q : Law) :
    signedDiff B p q S (insert i T) =
      signedDiff B p q S T - signedDiff B p q (S.erase i) T := by
  have hs : T ⊆ S.erase i := subset_erase.mpr ⟨ht,hn⟩
  have e (f : Law) := atom_split f B (notMem_erase i S) hs
  simp only [insert_erase hi] at e
  unfold signedDiff
  rw [e p,e q,card_insert_of_notMem hn,pow_succ]
  ring

theorem atom_eq_of_pass (hm : ∀ J ⊆ S, pass B p J = pass B q J) (ht : T ⊆ S) :
    atom B p S T = atom B q S T := by
  induction T using Finset.induction_on generalizing S with
  | empty => exact hm _ Subset.rfl
  | @insert i T hn ih =>
    obtain ⟨hi,hT⟩ := insert_subset_iff.mp ht
    have hu : T ⊆ S.erase i := subset_erase.mpr ⟨hT,hn⟩
    have e := ih (fun J hJ => hm J (hJ.trans (erase_subset i S))) hu
    rw [atom_split p B (notMem_erase i S) hu,atom_split q B (notMem_erase i S) hu,
        insert_erase hi,ih hm hT] at e
    exact add_left_cancel e

theorem atom_eq_of_match (hm : Match B k p q) (hs : S ⊆ B) (hc : S.card ≤ k)
    (ht : T ⊆ S) : atom B p S T = atom B q S T :=
  atom_eq_of_pass (fun J hJ => hm J (hJ.trans hs) ((card_le_card hJ).trans hc)) ht

theorem signed_constant (hn : ∀ I : Labels, I ⊂ S → pass B p I = pass B q I)
    (ht : T ⊆ S) :
    signedDiff B p q S T = pass B q S - pass B p S := by
  induction T using Finset.induction_on with
  | empty => exact signed_empty _ _ _ _
  | @insert i T hi ih =>
    obtain ⟨hx,ht⟩ := insert_subset_iff.mp ht
    have hu : T ⊆ S.erase i := subset_erase.mpr ⟨ht,hi⟩
    have he := atom_eq_of_pass
      (fun J hJ => hn J (Finset.ssubset_of_subset_of_ssubset hJ (erase_ssubset hx))) hu
    rw [signed_insert hx ht hi,ih ht]
    simp [signedDiff,he]

theorem signed_affine (hm : Match B (S.card-2) p q) (hs : S ⊆ B) (ht : T ⊆ S) :
    signedDiff B p q S T = (pass B q S - pass B p S) +
      ∑ i ∈ T, (pass B p (S.erase i) - pass B q (S.erase i)) := by
  induction T using Finset.induction_on with
  | empty => simp [signed_empty]
  | @insert i T hi ih =>
    obtain ⟨hx,ht⟩ := insert_subset_iff.mp ht
    have hn : ∀ I : Labels, I ⊂ S.erase i → pass B p I = pass B q I := by
      intro I hI
      refine hm I (hI.1.trans ((erase_subset i S).trans hs)) ?_
      have := card_lt_card hI
      rw [card_erase_of_mem hx] at this
      omega
    rw [signed_insert hx ht hi,ih ht, signed_constant hn (subset_erase.mpr ⟨ht,hi⟩),
        sum_insert hi]
    ring

theorem first_difference (h : pass B p B ≠ pass B q B) (hm : Match B k p q) :
    ∃ S ⊆ B, k+1 ≤ S.card ∧ pass B p S ≠ pass B q S ∧
      ∀ I : Labels, I ⊂ S → pass B p I = pass B q I := by
  classical
  let D := B.powerset.filter (fun I => pass B p I ≠ pass B q I)
  have hd : B ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image D card ⟨_,hd⟩
  obtain ⟨hs,hn⟩ := mem_filter.mp hs
  have hb := mem_powerset.mp hs
  refine ⟨S,hb,Nat.lt_of_not_le (fun hc => hn (hm S hb hc)),hn,?_⟩
  intro I hi
  by_contra hh
  exact (card_lt_card hi).not_ge (hmin I (mem_filter.mpr
    ⟨mem_powerset.mpr (hi.1.trans hb),hh⟩))

end
end ConstrainedZeta.Hidden.B5
