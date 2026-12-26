import Analysis.HiddenShortProof

/-! B4. A Boolean parity trade replaces importance sampling. For each
base block avoiding R, pair the elements of R with distinct block elements.
The two systems differ on the even and odd faces. Fill unused slots on
both sides with the same block containing R. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

variable {U R H I : Labels} {b k n N : ℕ}

private structure Pairing (R H : Labels) where
  p : ℕ → ℕ
  into : ∀ x ∈ R, p x ∈ H
  inj : Set.InjOn p (R : Set ℕ)
  sep : Disjoint R H

private theorem pairable (h : R.card ≤ H.card) (hd : Disjoint R H) :
    Nonempty (Pairing R H) := by
  obtain ⟨C,hc,he⟩ := exists_subset_card_eq h
  let e := Finset.equivOfCardEq he.symm
  let p := fun x => if hx : x ∈ R then (e ⟨x,hx⟩).val else 0
  refine ⟨p,?_,?_,hd⟩
  · intro x hx
    simpa [p,hx] using hc (e ⟨x,hx⟩).property
  · intro x hx y hy eq
    change x ∈ R at hx
    change y ∈ R at hy
    simp only [p,dif_pos hx,dif_pos hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))

private def row (a : Pairing R H) (T : Labels) := (H \ T.image a.p) ∪ T

private theorem row_valid (a : Pairing R H) (hu : H ∈ U.powersetCard b)
    (hr : R ⊆ U) {T : Labels} (ht : T ⊆ R) : row a T ∈ U.powersetCard b := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hi : T.image a.p ⊆ H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact a.into _ (ht hy)
  have hd : Disjoint (H \ T.image a.p) T := a.sep.symm.mono sdiff_subset ht
  refine mem_powersetCard.mpr ⟨union_subset (sdiff_subset.trans hs) (ht.trans hr),?_⟩
  rw [row,card_union_of_disjoint hd,card_sdiff_of_subset hi,
    card_image_iff.mpr (a.inj.mono (show (T : Set ℕ) ⊆ R from ht))]
  have hle := card_le_card hi
  rw [card_image_iff.mpr (a.inj.mono (show (T : Set ℕ) ⊆ R from ht))] at hle
  omega

private def leftRow (a : Pairing R H) (T : Labels) :=
  if Even T.card then row a R else row a T
private def rightRow (a : Pairing R H) (T : Labels) :=
  if Even T.card then row a T else row a R

private theorem invisible (a : Pairing R H) (hi : I.card < R.card) :
    ∃ x ∈ R, x ∉ I ∧ a.p x ∉ I := by
  by_contra! h
  let f := fun x => if x ∈ I then x else a.p x
  have hm : Set.MapsTo f (R : Set ℕ) I := by
    intro x hx
    by_cases hx' : x ∈ I
    · simp [f,hx']
    · simpa [f,hx'] using h x hx hx'
  apply hi.not_ge
  apply card_le_card_of_injOn f hm
  intro x hx y hy he
  unfold f at he
  split_ifs at he with h1 h2
  · exact he
  · exact False.elim (disjoint_left.mp a.sep hx (he.symm ▸ a.into y hy))
  · exact False.elim (disjoint_left.mp a.sep hy (he ▸ a.into x hx))
  · exact a.inj hx hy he

private theorem swap_sum (a : Pairing R H) (hi : I.card < R.card) (F : Labels → ℝ) :
    ∑ T ∈ R.powerset, F (leftRow a T ∩ I) =
    ∑ T ∈ R.powerset, F (rightRow a T ∩ I) := by
  obtain ⟨x,hx,h1,h2⟩ := invisible a hi
  let V := R.erase x
  have ha : ∀ T ∈ V.powerset, x ∉ T :=
    fun T ht hm => notMem_erase _ _ (mem_powerset.mp ht hm)
  have hd : Disjoint V.powerset (V.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro T hT h
    obtain ⟨S,_,rfl⟩ := mem_image.mp h
    exact ha _ hT (mem_insert_self _ _)
  have hin : Set.InjOn (insert x) (V.powerset : Set Labels) := by
    intro T hT S hS heq
    have he := congrArg (fun W : Labels => W.erase x) heq
    simpa [ha T hT,ha S hS] using he
  have split (G : Labels → ℝ) : ∑ T ∈ R.powerset, G T =
      ∑ T ∈ V.powerset, (G T + G (insert x T)) := by
    have eq : R.powerset = V.powerset ∪ V.powerset.image (insert x) := by
      rw [← powerset_insert];simp [V,hx]
    rw [eq,sum_union hd,sum_image hin,sum_add_distrib]
  rw [split, split (fun T => F (rightRow a T ∩ I))]
  refine sum_congr rfl fun T hT => ?_
  have he : row a (insert x T) ∩ I = row a T ∩ I := by
    ext y
    by_cases hy : y ∈ I
    · have ne : y ≠ x := by rintro rfl; contradiction
      have np : y ≠ a.p x := by rintro rfl; contradiction
      simp [row,hy,ne,np]
    · simp [hy]
  by_cases h : Even T.card <;>
    simp [leftRow,rightRow,card_insert_of_notMem (ha T hT),Nat.even_add_one,h,he,add_comm]

def AllHit (A : Fin N → Labels) (S : Labels) := ∀ j, ¬ Disjoint S (A j)

structure Trade (U R : Labels) (b n : ℕ) (A B : Fin N → Labels) : Prop where
  left : ∀ j, A j ∈ U.powersetCard b
  right : ∀ j, B j ∈ U.powersetCard b
  match_low : ∀ I : Labels, I.card < R.card → ∀ F : Labels → ℝ,
    ∑ j, F (A j ∩ I) = ∑ j, F (B j ∩ I)
  cover : AllHit A R
  lower : ∀ S ⊆ U, AllHit B S → n < S.card + R.card

theorem parity_trade (hu : U.card = 2*b) (hr : R ⊆ U) (hpos : 0 < R.card)
    (hb : R.card ≤ b) (D : Fin N → Labels) (hd : ∀ j, D j ∈ U.powersetCard b)
    (miss : ∀ S ⊆ U, S.card ≤ n → ∃ j, Disjoint S (D j)) :
    ∃ A B : Fin (N * 2^R.card) → Labels, Trade U R b n A B := by
  obtain ⟨C,hc,he⟩ := exists_subset_card_eq (show b ≤ (U \ R).card by
    rw [card_sdiff_of_subset hr,hu]; omega)
  let H := fun j => if Disjoint R (D j) then D j else C
  have spec (j) : H j ∈ U.powersetCard b ∧ Disjoint R (H j) := by
    unfold H
    split
    · exact ⟨hd j,by assumption⟩
    · exact ⟨mem_powersetCard.mpr ⟨hc.trans sdiff_subset,he⟩,
        (subset_sdiff.mp hc).2.symm⟩
  let a (j) : Pairing R (H j) := Classical.choice (pairable
    (by rw [(mem_powersetCard.mp (spec j).1).2]; exact hb) (spec j).2)
  let J := Fin N × ↥R.powerset
  have card : Fintype.card J = N * 2^R.card := by simp [J,card_powerset]
  let e : J ≃ Fin (N * 2^R.card) := Fintype.equivFinOfCardEq card
  let A := fun j => leftRow (a (e.symm j).1) (e.symm j).2.val
  let B := fun j => rightRow (a (e.symm j).1) (e.symm j).2.val
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · intro j
    unfold A leftRow
    split
    · exact row_valid _ (spec _).1 hr (Subset.refl _)
    · exact row_valid _ (spec _).1 hr (mem_powerset.mp (e.symm j).2.property)
  · intro j
    unfold B rightRow
    split
    · exact row_valid _ (spec _).1 hr (mem_powerset.mp (e.symm j).2.property)
    · exact row_valid _ (spec _).1 hr (Subset.refl _)
  · intro I hi F
    have eu (G : J → ℝ) : ∑ j, G (e.symm j) = ∑ j, G j := Equiv.sum_comp e.symm G
    refine (eu (fun j => F (leftRow (a j.1) j.2.val ∩ I))).trans (Eq.trans ?_ (eu (fun j => F (rightRow (a j.1) j.2.val ∩ I))).symm)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    exact (sum_subtype R.powerset (fun _ => Iff.rfl)
      (fun T => F (leftRow (a j) T ∩ I))).symm.trans ((swap_sum (a j) hi F).trans
      (sum_subtype R.powerset (fun _ => Iff.rfl) (fun T => F (rightRow (a j) T ∩ I))))
  · intro j h
    let T : Labels := (e.symm j).2.val
    have ht : T ⊆ R := mem_powerset.mp (e.symm j).2.property
    change Disjoint R (leftRow (a (e.symm j).1) T) at h
    unfold leftRow at h
    split at h
    · obtain ⟨x,hx⟩ := card_pos.mp hpos
      exact disjoint_left.mp h hx (mem_union_right _ hx)
    · rename_i ho
      have ne : T.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at ho
        exact ho Even.zero
      obtain ⟨x,hx⟩ := ne
      exact disjoint_left.mp h (ht hx) (mem_union_right _ hx)
  · intro S hs hit
    by_contra! h
    obtain ⟨j,hj⟩ := miss (S ∪ R) (union_subset hs hr) ((card_union_le _ _).trans h)
    have hp : H j = D j := if_pos (hj.mono_left subset_union_right)
    let w : J := (j,⟨∅,mem_powerset.mpr (empty_subset _)⟩)
    have heq : B (e w) = D j := by simp [B,w,rightRow,row,hp]
    apply hit (e w)
    rw [heq]
    exact hj.mono_left subset_union_left

theorem Trade.short_lower {A B : Fin N → Labels} (pair : Trade U R b n A B)
    (hn : 2*R.card ≤ n) (S : Labels) (hs : S ⊆ U) (h : AllHit A S) :
    R.card ≤ S.card := by
  by_contra! hlt
  have eq := pair.match_low S hlt (fun T => if T = ∅ then 1 else 0)
  have ha : ∀ i, A i ∩ S ≠ ∅ :=
    fun i he => h i (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm];exact he))
  simp only [ha,if_false,sum_const_zero] at eq
  have hb : AllHit B S := by
    intro j hj
    have he : B j ∩ S = ∅ := disjoint_iff_inter_eq_empty.mp hj.symm
    have hpos : 0 < ∑ i, if B i ∩ S = ∅ then (1:ℝ) else 0 := by
      apply sum_pos' _ ⟨j,mem_univ j,by simp [he]⟩
      intro i _
      split <;> simp
    exact hpos.ne eq
  have := pair.lower S hs hb
  omega
end
end ConstrainedZeta.Hidden
