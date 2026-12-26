import Analysis.BinaryBase

/-! Equal fiber counts from the absence of short dual words. Expand the
indicator of a prescribed restriction as a product of binary characters. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Code
open Finset
noncomputable section
open scoped Classical

variable {M X : Type} [AddCommGroup M] {F : M → X → Bit} {k : ℕ}

private def signBit (t : Bit) : ℝ := if t = 0 then 1 else -1

private theorem sign_add (a b : Bit) : signBit (a+b) = signBit a * signBit b := by
  have h : ∀ u : Bit, u = 0 ∨ u = 1 := by decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;>
    simp only [zero_add,add_zero,show (1:Bit)+1 = 0 by decide] <;> norm_num [signBit]

private theorem prod_sign (T : Finset X) (g : X → Bit) :
    ∏ i ∈ T, signBit (g i) = signBit (∑ i ∈ T, g i) := by
  induction T using Finset.induction_on with
  | empty => simp [signBit]
  | @insert i T hi ih => rw [prod_insert hi,sum_insert hi,sign_add,ih]

theorem Binary.relabel (hf : Binary F) (σ : Equiv.Perm X) :
    Binary (fun u x => F u (σ x)) := by
  refine ⟨fun a b e => hf.inj ?_,fun u v x => hf.add u v _⟩
  funext x
  simpa using congrFun e (σ.symm x)

omit [AddCommGroup M] in
theorem DualGt.relabel (hd : DualGt F k) (σ : Equiv.Perm X) :
    DualGt (fun u x => F u (σ x)) k := by
  intro S hn hk
  obtain ⟨u,hu⟩ := hd (S.map σ.toEmbedding) hn.map (by simpa using hk)
  exact ⟨u,by simpa only [sum_map,Equiv.toEmbedding_apply] using hu⟩

variable [Fintype M]

private theorem cancel (hf : Binary F) (hd : DualGt F k)
    (T : Finset X) (hn : T.Nonempty) (ht : T.card ≤ k) (y : X → Bit) :
    ∑ u, ∏ i ∈ T, signBit (F u i - y i) = 0 := by
  obtain ⟨v,hv⟩ := hd T hn ht
  let f := fun u => ∏ i ∈ T, signBit (F u i - y i)
  have e (u : M) : f (v+u) = -f u := by
    have h : ∀ i, F (v+u) i - y i = F v i + (F u i - y i) := by
      intro i
      rw [hf.add,add_sub_assoc]
    unfold f
    simp_rw [h,sign_add]
    rw [prod_mul_distrib,prod_sign T (F v)]
    simp only [signBit,if_neg hv,neg_one_mul]
  have eq : ∑ u, f (v+u) = ∑ u, f u := Equiv.sum_comp (Equiv.addLeft v) f
  simp_rw [e,sum_neg_distrib] at eq
  change ∑ u, f u = 0
  linarith

def cell (F : M → X → Bit) (S : Finset X) (y : X → Bit) : Finset M :=
  univ.filter (fun u => ∀ x ∈ S, F u x = y x)

theorem cell_count (hf : Binary F) (hd : DualGt F k)
    (S : Finset X) (hs : S.card ≤ k) (y : X → Bit) :
    ((cell F S y).card : ℝ) * 2^S.card = Fintype.card M := by
  let f := fun u x => signBit (F u x - y x)
  have one (u : M) : (∏ x ∈ S, (f u x + 1)) =
      if ∀ x ∈ S, F u x = y x then (2:ℝ)^S.card else 0 := by
    split
    · rename_i h
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by norm_num [f,h i hi,signBit]
    · rename_i h
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      exact prod_eq_zero hi (by simp [f,signBit,sub_ne_zero.mpr hne])
  have eq : ∑ u, ∏ x ∈ S, (f u x + 1) = ((cell F S y).card : ℝ) * 2^S.card := by
    simp_rw [one]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [← eq]
  simp_rw [prod_add_one]
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  · intro T hT hn
    exact cancel hf hd T (nonempty_iff_ne_empty.mpr hn)
      ((card_le_card (mem_powerset.mp hT)).trans hs) y

theorem restriction_surjective (hf : Binary F) (hd : DualGt F k)
    (S : Finset X) (hs : S.card ≤ k) :
    Function.Surjective (fun u (x : S) => F u x) := by
  intro y
  let f : X → Bit := fun x => if h : x ∈ S then y ⟨x,h⟩ else 0
  have hn : (cell F S f).Nonempty := by
    by_contra h
    have eq := cell_count hf hd S hs f
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul] at eq
    exact (show (0:ℝ) < Fintype.card M by exact_mod_cast Fintype.card_pos).ne eq
  obtain ⟨u,hu⟩ := hn
  refine ⟨u,funext fun i => ?_⟩
  simpa [f,i.property] using (mem_filter.mp hu).2 i i.property

/-- Count of each restriction among the nonzero messages. -/
def nonzeroCount (F : M → X → Bit) (S : Finset X) (y : X → Bit) : ℕ :=
  ((cell F S y).filter (fun u => u ≠ 0)).card

theorem delete_zero (hf : Binary F) (S : Finset X) (y : X → Bit) :
    nonzeroCount F S y = (cell F S y).card - if ∀ x ∈ S, y x = 0 then 1 else 0 := by
  have he : (cell F S y).filter (fun u => u ≠ 0) = (cell F S y).erase 0 := by
    ext u
    simp [and_comm]
  have hz : 0 ∈ cell F S y ↔ ∀ x ∈ S, y x = 0 := by
    simp [cell,hf.zero,eq_comm]
  rw [nonzeroCount,he]
  split
  · exact card_erase_of_mem (hz.mpr (by assumption))
  · rw [erase_eq_of_notMem (mt hz.mp (by assumption)),Nat.sub_zero]

theorem indistinguishable (hf : Binary F) (hd : DualGt F k)
    (σ : Equiv.Perm X) (S : Finset X) (hs : S.card ≤ k) (y : X → Bit) :
    nonzeroCount (fun u x => F u (σ x)) S y = nonzeroCount F S y := by
  have h := hf.relabel σ
  have e := mul_right_cancel₀ (show (2:ℝ)^S.card ≠ 0 by positivity)
    ((cell_count h (hd.relabel σ) S hs y).trans (cell_count hf hd S hs y).symm)
  rw [delete_zero h,delete_zero hf,Nat.cast_injective (R := ℝ) e]

end
end ConstrainedZeta.Hidden.Code
