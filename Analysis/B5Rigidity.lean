import Analysis.B5Cut

/-! The equality case has no mixed interior/exterior lifts. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {B S T H : Labels} {p q : Law} {k j : ℕ} {a : ℝ}

/-- In a law where j occurs only alone, its first marginal is its singleton mass. -/
theorem singleton_marginal (hp : IsLaw B.powerset p) (hj : j ∈ B)
    (h : ∀ H ∈ support B p, j ∈ H → H = {j}) :
    atom B p {j} {j} = p {j} := by
  unfold atom
  rw [sum_eq_single_of_mem {j} (mem_powerset.mpr (singleton_subset_iff.mpr hj)),inter_self,if_pos rfl]
  intro X hx hn
  split
  · rename_i he
    have hi : j ∈ X := (mem_inter.mp (show j ∈ X ∩ {j} by rw [he]; simp)).1
    exact le_antisymm (le_of_not_gt (fun hpos => hn (h X (mem_support.mpr
      ⟨mem_powerset.mp hx,hpos⟩) hi))) (hp.1 X hx)
  · rfl

namespace Core

theorem outside_left (c : Core B S p q k a) (hp : IsLaw B.powerset p)
    (hq : IsLaw B.powerset q) (hk : 3 ≤ k) (hm : Match B k p q) (hj : j ∈ B \ S) :
    ∀ H ∈ support B p, j ∈ H → H = {j} := by
  intro X hx hmem
  by_cases hs : X ∈ singles (B \ S)
  · obtain ⟨i,_,rfl⟩ := mem_singles.mp hs
    rw [mem_singleton.mp hmem]
  have ho : X ∩ S ∈ oddPart S := by
    rw [← c.image]
    exact mem_image.mpr ⟨X,mem_sdiff.mpr ⟨hx,hs⟩,rfl⟩
  obtain ⟨ht,hodd⟩ := mem_oddPart.mp ho
  have hn : (X ∩ S).Nonempty := card_pos.mp (Nat.pos_of_ne_zero
    (fun e => Nat.not_even_iff_odd.mpr hodd (e.symm ▸ Even.zero)))
  have hf : atom B (cut j p) S (X ∩ S) = atom B p S (X ∩ S) := by
    apply cut_full hp
    intro Y hy he
    rwa [c.unique_lift hn hy hx he rfl]
  have e := c.diff _ ht
  have ez := c.affine_zero hp hq hk hm hj _ ht
  rw [signedDiff,hodd.neg_one_pow] at e ez
  exfalso
  linarith [c.pos,(cut_bounds hq j S (X ∩ S)).2]

theorem outside_right (c : Core B S p q k a) (hp : IsLaw B.powerset p)
    (hq : IsLaw B.powerset q) (hk : 3 ≤ k) (hm : Match B k p q) (hj : j ∈ B \ S) :
    ∀ H ∈ support B q, j ∈ H → H = {j} := by
  intro X hx hmem
  apply Subset.antisymm _ (singleton_subset_iff.mpr hmem)
  intro i hi
  let I : Labels := {j,i}
  have hb : I ⊆ B := insert_subset_iff.mpr ⟨(mem_sdiff.mp hj).1,
    singleton_subset_iff.mpr ((mem_support.mp hx).1 hi)⟩
  have hn : I.card ≤ k := by
    have := card_insert_le j ({i} : Labels)
    rw [card_singleton] at this
    exact this.trans (by omega)
  have hI : I ⊆ X := insert_subset_iff.mpr ⟨hmem,singleton_subset_iff.mpr hi⟩
  have hpos : 0 < atom B p I I := by
    rw [atom_eq_of_match hm hb hn Subset.rfl]
    exact (atom_pos_iff hq).mpr ⟨X,hx,inter_eq_right.mpr hI⟩
  obtain ⟨Y,hy,he⟩ := (atom_pos_iff hp).mp hpos
  have hY := inter_eq_right.mp he
  have eq := c.outside_left hp hq hk hm hj Y hy (hY (mem_insert_self _ _))
  rw [← eq]
  exact hY (mem_insert_of_mem (mem_singleton_self _))

theorem outside_eq (c : Core B S p q k a) (hp : IsLaw B.powerset p)
    (hq : IsLaw B.powerset q) (hk : 3 ≤ k) (hm : Match B k p q) (hj : j ∈ B \ S) :
    p {j} = q {j} := by
  have h := (mem_sdiff.mp hj).1
  rw [← singleton_marginal hp h (c.outside_left hp hq hk hm hj),
    ← singleton_marginal hq h (c.outside_right hp hq hk hm hj)]
  exact atom_eq_of_match hm (singleton_subset_iff.mpr h) (by rw [card_singleton]; omega) Subset.rfl

theorem off_core (c : Core B S p q k a) (hp : IsLaw B.powerset p)
    (hq : IsLaw B.powerset q) (hk : 3 ≤ k) (hm : Match B k p q)
    (hb : H ⊆ B) (hn : ¬ H ⊆ S) :
    p H = q H ∧ (0 < p H ↔ H ∈ singles (B \ S)) := by
  obtain ⟨i,hi,his⟩ := not_subset.mp hn
  have hj := mem_sdiff.mpr ⟨hb hi,his⟩
  by_cases he : H = {i}
  · rw [he]
    exact ⟨c.outside_eq hp hq hk hm hj,iff_of_true
      (mem_support.mp (c.single (mem_singles.mpr ⟨i,hb hi,rfl⟩))).2
      (mem_singles.mpr ⟨i,hj,rfl⟩)⟩
  have h1 : p H ≤ 0 := le_of_not_gt (fun hv => he
    (c.outside_left hp hq hk hm hj H (mem_support.mpr ⟨hb,hv⟩) hi))
  have h2 : q H ≤ 0 := le_of_not_gt (fun hv => he
    (c.outside_right hp hq hk hm hj H (mem_support.mpr ⟨hb,hv⟩) hi))
  refine ⟨by linarith [hp.1 H (mem_powerset.mpr hb),hq.1 H (mem_powerset.mpr hb)],?_,?_⟩
  · intro h
    exact (h1.not_gt h).elim
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_singles.mp h
    exact (he (by rw [mem_singleton.mp hi])).elim

theorem raw_diff (c : Core B S p q k a) (hp : IsLaw B.powerset p)
    (hq : IsLaw B.powerset q) (hk : 3 ≤ k) (hm : Match B k p q) (ht : T ⊆ S) :
    (-1 : ℝ)^T.card * (q T - p T) = a := by
  have e : atom B q S T - atom B p S T = q T - p T := by
    unfold atom
    rw [← sum_sub_distrib,sum_eq_single_of_mem T (mem_powerset.mpr (ht.trans c.sub)),
      inter_eq_left.mpr ht, if_pos rfl, if_pos rfl]
    intro X hx hne
    by_cases hs : X ⊆ S
    · simp [inter_eq_left.mpr hs,hne]
    · rw [(c.off_core hp hq hk hm (mem_powerset.mp hx) hs).1,sub_self]
  simpa only [signedDiff,e] using c.diff T ht

end Core
end
end ConstrainedZeta.Hidden.B5
