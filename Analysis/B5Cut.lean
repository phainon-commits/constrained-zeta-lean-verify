import Analysis.B5Lower
import Analysis.B5Affine

/-! A single exterior coordinate gives an affine signed discrepancy.
At equality this discrepancy vanishes. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {B S T H : Labels} {p q : Law} {k j : ℕ} {a : ℝ}

def cut (j : ℕ) (p : Law) : Law := fun H => if j ∈ H then p H else 0

theorem pass_cut (B I : Labels) (p : Law) (j : ℕ) :
    pass B (cut j p) I = pass B p I - pass B p (insert j I) := by
  unfold pass atom cut
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro H _
  simp only [← disjoint_iff_inter_eq_empty,disjoint_insert_right]
  by_cases h : j ∈ H <;> simp [h]

theorem cut_bounds (hp : IsLaw B.powerset p) (j : ℕ) (S T : Labels) :
    0 ≤ atom B (cut j p) S T ∧ atom B (cut j p) S T ≤ atom B p S T := by
  constructor
  · apply sum_nonneg
    intro H hh
    unfold cut
    split_ifs <;> first | exact le_rfl | exact hp.1 H hh
  · apply sum_le_sum
    intro H hh
    unfold cut
    split_ifs <;> first | exact le_rfl | exact hp.1 H hh

theorem cut_zero (hp : IsLaw B.powerset p)
    (hz : ∀ H ∈ support B p, H ∩ S = T → j ∉ H) : atom B (cut j p) S T = 0 := by
  apply sum_eq_zero
  intro H hH
  unfold cut
  split_ifs with he hj
  · exact le_antisymm (le_of_not_gt (fun h =>
      hz H (mem_support.mpr ⟨mem_powerset.mp hH,h⟩) he hj)) (hp.1 H hH)
  all_goals rfl

theorem cut_full (hp : IsLaw B.powerset p)
    (hz : ∀ H ∈ support B p, H ∩ S = T → j ∈ H) :
    atom B (cut j p) S T = atom B p S T := by
  apply sum_congr rfl
  intro H hH
  unfold cut
  split_ifs with he hj
  · rfl
  · exact le_antisymm (hp.1 H hH) (le_of_not_gt (fun h =>
      hj (hz H (mem_support.mpr ⟨mem_powerset.mp hH,h⟩) he)))
  · rfl

theorem cut_pos (hp : IsLaw B.powerset p) (hH : H ∈ support B p) (hj : j ∈ H) (S : Labels) :
    0 < atom B (cut j p) S (H ∩ S) := by
  obtain ⟨hs,hpos⟩ := mem_support.mp hH
  refine sum_pos' ?_ ⟨H,mem_powerset.mpr hs,by simp [cut,hj,hpos]⟩
  intro X hx
  unfold cut
  split_ifs <;> first | exact le_rfl | exact hp.1 X hx

namespace Core

theorem inside (_c : Core B S p q k a) (hH : H ∈ support B p)
    (hne : (H ∩ S).Nonempty) : H ∈ support B p \ singles (B \ S) := by
  refine mem_sdiff.mpr ⟨hH,?_⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_singles.mp h
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hx,hxs⟩ := mem_inter.mp hx
  exact (mem_sdiff.mp hi).2 ((mem_singleton.mp hx) ▸ hxs)

theorem unique_lift (c : Core B S p q k a) (hne : T.Nonempty)
    {X Y : Labels} (hx : X ∈ support B p) (hy : Y ∈ support B p)
    (ex : X ∩ S = T) (ey : Y ∩ S = T) : X = Y :=
  c.inj (c.inside hx (ex.symm ▸ hne)) (c.inside hy (ey.symm ▸ hne)) (ex.trans ey.symm)

theorem no_even (c : Core B S p q k a) (hne : T.Nonempty) (he : Even T.card)
    (hH : H ∈ support B p) (eq : H ∩ S = T) : False := by
  have hm := c.inside hH (eq.symm ▸ hne)
  have ho : T ∈ oddPart S := c.image ▸ mem_image.mpr ⟨H,hm,eq⟩
  exact (Nat.not_even_iff_odd.mpr (mem_oddPart.mp ho).2) he

theorem affine_zero (c : Core B S p q k a) (hp : IsLaw B.powerset p)
    (hq : IsLaw B.powerset q) (hk : 3 ≤ k) (hm : Match B k p q) (hj : j ∈ B \ S) :
    ∀ T ⊆ S, signedDiff B (cut j p) (cut j q) S T = 0 := by
  have hsize := c.size
  have hh : Match B (S.card-2) (cut j p) (cut j q) := by
    intro I hi hn
    have hc := card_insert_le j I
    rw [pass_cut,pass_cut,hm I hi (by omega),
      hm _ (insert_subset_iff.mpr ⟨(mem_sdiff.mp hj).1,hi⟩) (by omega)]
  refine affine_eq_zero (by omega) c.pos (fun _ => signed_affine hh c.sub) ?_ ?_ ?_
  · intro i hi
    have hpi := c.single (mem_singles.mpr ⟨i,c.sub hi,rfl⟩)
    have h0 : atom B (cut j p) S {i} = 0 := by
      apply cut_zero hp
      intro X hx he
      have hi' : ({i} : Labels) ⊆ S := singleton_subset_iff.mpr hi
      rw [c.unique_lift (singleton_nonempty _) hx hpi he (inter_eq_left.mpr hi')]
      exact fun h => (mem_sdiff.mp hj).2 (hi' h)
    rw [signedDiff,h0,card_singleton,pow_one]
    linarith [(cut_bounds hq j S {i}).1]
  · intro T ht hne he
    have hp0 : atom B p S T = 0 := le_antisymm (le_of_not_gt (by
      intro h
      obtain ⟨H,hH,heq⟩ := (atom_pos_iff hp).mp h
      exact c.no_even hne he hH heq)) (atom_nonneg hp S T)
    have eq := c.diff T ht
    rw [signedDiff,he.neg_one_pow] at eq ⊢
    obtain ⟨hl,hu⟩ := cut_bounds hq j S T
    obtain ⟨hl',hu'⟩ := cut_bounds hp j S T
    constructor <;> linarith
  · intro T ht ho
    have eq := c.diff T ht
    rw [signedDiff,ho.neg_one_pow] at eq ⊢
    obtain ⟨hl,hu⟩ := cut_bounds hq j S T
    by_cases h : ∃ H ∈ support B p, H ∩ S = T ∧ j ∈ H
    · obtain ⟨H,hH,he,hj'⟩ := h
      have hne : T.Nonempty := nonempty_iff_ne_empty.mpr (by
        intro h0
        rw [h0,card_empty] at ho
        exact (Nat.not_even_iff_odd.mpr ho) Even.zero)
      have hf : atom B (cut j p) S T = atom B p S T := by
        apply cut_full hp
        intro X hx ex
        rwa [c.unique_lift hne hx hH ex he]
      right
      linarith
    · have hz : atom B (cut j p) S T = 0 := cut_zero hp
        (fun X hx ex hmem => h ⟨X,hx,ex,hmem⟩)
      left
      linarith

end Core
end
end ConstrainedZeta.Hidden.B5
