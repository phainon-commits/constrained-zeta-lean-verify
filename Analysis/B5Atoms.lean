import Analysis.B5Base

/-! Positivity, binary splitting and the singleton characterization of minimality. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {B S T H : Labels} {p q : Law} {i : ℕ}

@[simp] theorem mem_support : H ∈ support B p ↔ H ⊆ B ∧ 0 < p H := by
  simp [support]

theorem atom_nonneg (hp : IsLaw B.powerset p) (S T : Labels) : 0 ≤ atom B p S T := by
  apply sum_nonneg
  intro H h
  split
  · exact hp.1 H h
  · exact le_rfl

theorem atom_pos_iff (hp : IsLaw B.powerset p) :
    0 < atom B p S T ↔ ∃ H ∈ support B p, H ∩ S = T := by
  constructor
  · intro h
    by_contra! hn
    apply h.ne'
    apply sum_eq_zero
    intro H hH
    split
    · rename_i he
      exact le_antisymm (le_of_not_gt fun hpos =>
        hn H (mem_support.mpr ⟨mem_powerset.mp hH,hpos⟩) he) (hp.1 H hH)
    · rfl
  · rintro ⟨H,hH,he⟩
    obtain ⟨hs,ht⟩ := mem_support.mp hH
    refine sum_pos' ?_ ⟨H,mem_powerset.mpr hs,by rwa [if_pos he]⟩
    intro X hx
    split
    · exact hp.1 X hx
    · exact le_rfl

theorem atom_full (p : Law) (ht : T ⊆ B) : atom B p B T = p T := by
  unfold atom
  rw [sum_eq_single_of_mem T (mem_powerset.mpr ht), inter_eq_left.mpr ht,if_pos rfl]
  intro H hH hn
  rw [inter_eq_left.mpr (mem_powerset.mp hH), if_neg hn]

theorem pass_full (B : Labels) (p : Law) : pass B p B = p ∅ :=
  atom_full p (empty_subset _)

theorem pass_empty (hp : IsLaw B.powerset p) : pass B p ∅ = 1 := by
  simpa [pass,atom] using hp.2

theorem minimal_iff (hp : IsLaw B.powerset p) :
    Minimal B p ↔ p ∅ = 0 ∧ singles B ⊆ support B p := by
  unfold Minimal
  rw [pass_full]
  constructor
  · rintro ⟨h0,hm⟩
    refine ⟨h0,?_⟩
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨H,hH,hd⟩ := (atom_pos_iff hp).mp (hm _ (erase_ssubset hi))
    obtain ⟨hb,hpos⟩ := mem_support.mp hH
    have hn : H.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro he
      rw [he,h0] at hpos
      exact lt_irrefl _ hpos)
    have he : H = {i} := by
      have hx : ∀ j ∈ H, j = i := fun j hj => by
        by_contra h
        exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hd) hj
          (mem_erase.mpr ⟨h,hb hj⟩)
      obtain ⟨j,hj⟩ := hn
      exact Subset.antisymm (fun a ha => mem_singleton.mpr (hx a ha))
        (singleton_subset_iff.mpr ((hx j hj) ▸ hj))
    rwa [← he]
  · rintro ⟨h0,h1⟩
    refine ⟨h0,fun I hI => ?_⟩
    obtain ⟨i,hi,hni⟩ := not_subset.mp hI.2
    apply (atom_pos_iff hp).mpr
    exact ⟨{i},h1 (mem_image.mpr ⟨i,hi,rfl⟩),disjoint_iff_inter_eq_empty.mp
      (disjoint_singleton_left.mpr hni)⟩

theorem atom_split (p : Law) (B : Labels) (hi : i ∉ S) (ht : T ⊆ S) :
    atom B p S T = atom B p (insert i S) T + atom B p (insert i S) (insert i T) := by
  unfold atom
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro H _
  have hiT : i ∉ T := fun h => hi (ht h)
  have hiH : i ∉ H ∩ S := fun h => hi (mem_inter.mp h).2
  by_cases h : i ∈ H
  · have e : H ∩ insert i S = insert i (H ∩ S) := by
      ext j
      by_cases hj : j = i <;> simp [hj,h]
    have ne : insert i (H ∩ S) ≠ T := fun he => hiT (he ▸ mem_insert_self _ _)
    have eq : insert i (H ∩ S) = insert i T ↔ H ∩ S = T := by
      constructor
      · intro he
        simpa [hiT,hiH] using congrArg (fun A : Labels => A.erase i) he
      · exact fun he => by rw [he]
    simp only [e,if_neg ne,eq,zero_add]
  · have e : H ∩ insert i S = H ∩ S := by
      ext j
      by_cases hj : j = i <;> simp [hj,h]
    have ne : H ∩ S ≠ insert i T := fun he => hiH (he.symm ▸ mem_insert_self _ _)
    simp [e,ne]

end
end ConstrainedZeta.Hidden.B5
