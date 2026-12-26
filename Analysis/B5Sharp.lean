import Analysis.B5Parity
import Analysis.B5Atoms

/-! B5 is sharp simultaneously for both laws, using parity classes on the
core and singleton failures at all other labels. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

private def uniform (D : Finset Labels) : Law :=
  fun H => if H ∈ D then (D.card : ℝ)⁻¹ else 0

private theorem uniform_nonneg (D : Finset Labels) (H : Labels) : 0 ≤ uniform D H := by
  unfold uniform
  split_ifs <;> positivity

private theorem uniform_sum {D E : Finset Labels} (hE : E ⊆ D) :
    ∑ H ∈ E, uniform D H = (E.card : ℝ) * (D.card : ℝ)⁻¹ := by
  calc
    _ = ∑ _H ∈ E, (D.card : ℝ)⁻¹ :=
      sum_congr rfl fun H hH => if_pos (hE hH)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem uniform_law {B : Labels} {D : Finset Labels} (hD : D ⊆ B.powerset)
    (hpos : 0 < D.card) : IsLaw B.powerset (uniform D) := by
  refine ⟨fun H _ => uniform_nonneg D H, ?_⟩
  have hsum : ∑ H ∈ D, uniform D H = ∑ H ∈ B.powerset, uniform D H :=
    sum_subset hD (fun _ _ h => if_neg h)
  have hreal : 0 < (D.card : ℝ) := by exact_mod_cast hpos
  rw [← hsum, uniform_sum Subset.rfl, mul_inv_cancel₀ hreal.ne']

private theorem uniform_support {B : Labels} {D : Finset Labels}
    (hD : D ⊆ B.powerset) (hpos : 0 < D.card) : support B (uniform D) = D := by
  have hreal : 0 < (D.card : ℝ) := by exact_mod_cast hpos
  ext H
  rw [mem_support]
  by_cases h : H ∈ D
  · simp [uniform, h, mem_powerset.mp (hD h), hreal]
  · simp [uniform, h]

private theorem uniform_pass {B : Labels} {D : Finset Labels} (hD : D ⊆ B.powerset)
    (I : Labels) :
    pass B (uniform D) I =
      ((D.filter fun H => H ∩ I = ∅).card : ℝ) * (D.card : ℝ)⁻¹ := by
  rw [pass, atom, ← sum_filter]
  rw [← sum_subset (filter_subset_filter _ hD)]
  · exact uniform_sum (filter_subset _ _)
  · intro H hH hn
    have hI := (mem_filter.mp hH).2
    have hm : H ∉ D := fun h => hn (mem_filter.mpr ⟨h, hI⟩)
    exact if_neg hm

private theorem core_disjoint {B S : Labels} {D : Finset Labels}
    (hD : D ⊆ S.powerset) : Disjoint D (singles (B \ S)) := by
  apply disjoint_left.mpr
  intro H hH hm
  obtain ⟨i, hi, rfl⟩ := mem_singles.mp hm
  exact (mem_sdiff.mp hi).2 (mem_powerset.mp (hD hH) (mem_singleton_self i))

private theorem core_union_subset {B S : Labels} {D : Finset Labels} (hS : S ⊆ B)
    (hD : D ⊆ S.powerset) : D ∪ singles (B \ S) ⊆ B.powerset := by
  intro H hH
  apply mem_powerset.mpr
  rcases mem_union.mp hH with h | h
  · exact (mem_powerset.mp (hD h)).trans hS
  · obtain ⟨i, hi, rfl⟩ := mem_singles.mp h
    exact singleton_subset_iff.mpr (mem_sdiff.mp hi).1

private theorem parity_filter (P : ℕ → Prop) [DecidablePred P] (S I : Labels) :
    ((S.powerset.filter fun H => P H.card).filter fun H => H ∩ I = ∅) =
      (S \ I).powerset.filter fun H => P H.card := by
  ext H
  simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_iff_inter_eq_empty]
  tauto

private theorem uniform_core_match {B S : Labels} {k : ℕ}
    (hS : S.card = k + 1)
    (hp : oddPart S ∪ singles (B \ S) ⊆ B.powerset)
    (hq : evenPart S ∪ singles (B \ S) ⊆ B.powerset)
    (heq : (oddPart S ∪ singles (B \ S)).card = (evenPart S ∪ singles (B \ S)).card) :
    Match B k (uniform (oddPart S ∪ singles (B \ S)))
      (uniform (evenPart S ∪ singles (B \ S))) := by
  intro I _ hI
  obtain ⟨x, hxS, hxI⟩ := exists_mem_notMem_of_card_lt_card (show I.card < S.card by omega)
  have hfree : 0 < (S \ I).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxS, hxI⟩⟩
  have hodd : ((oddPart S).filter fun H => H ∩ I = ∅) = oddPart (S \ I) :=
    parity_filter Odd S I
  have heven : ((evenPart S).filter fun H => H ∩ I = ∅) = evenPart (S \ I) :=
    parity_filter Even S I
  have hoddS : oddPart (S \ I) ⊆ S.powerset :=
    fun _ h => mem_powerset.mpr ((mem_oddPart.mp h).1.trans sdiff_subset)
  have hevenS : evenPart (S \ I) ⊆ S.powerset :=
    fun _ h => mem_powerset.mpr ((mem_evenPart.mp h).1.trans sdiff_subset)
  have hoddDisj := (core_disjoint (B := B) hoddS).mono Subset.rfl (filter_subset (fun H : Labels => H ∩ I = ∅) _)
  have hevenDisj := (core_disjoint (B := B) hevenS).mono Subset.rfl (filter_subset (fun H : Labels => H ∩ I = ∅) _)
  rw [uniform_pass hp, uniform_pass hq, heq, filter_union, filter_union, hodd, heven,
    card_union_of_disjoint hoddDisj, card_union_of_disjoint hevenDisj,
    odd_count hfree, even_count hfree]

/-- Both laws have exactly the B5 support bound for every choice of core. -/
theorem sharp {B S : Labels} {k : ℕ} (hSB : S ⊆ B) (hS : S.card = k + 1) :
    ∃ p q : Law, IsLaw B.powerset p ∧ IsLaw B.powerset q ∧ Minimal B p ∧
      0 < pass B q B ∧ Match B k p q ∧
      (support B p).card = cost B.card k ∧ (support B q).card = cost B.card k := by
  let P := oddPart S ∪ singles (B \ S)
  let Q := evenPart S ∪ singles (B \ S)
  have hodd : oddPart S ⊆ S.powerset := filter_subset _ _
  have heven : evenPart S ⊆ S.powerset := filter_subset _ _
  have hP := core_union_subset hSB hodd
  have hQ := core_union_subset hSB heven
  have hpos : 0 < S.card := by omega
  have hexp : S.card - 1 = k := by omega
  have hsumP : P.card = 2 ^ k + (B.card - S.card) := by
    change (oddPart S ∪ singles (B \ S)).card = _
    rw [card_union_of_disjoint (core_disjoint hodd), odd_count hpos, singles_card,
      card_sdiff_of_subset hSB, hexp]
  have hsumQ : Q.card = 2 ^ k + (B.card - S.card) := by
    change (evenPart S ∪ singles (B \ S)).card = _
    rw [card_union_of_disjoint (core_disjoint heven), even_count hpos, singles_card,
      card_sdiff_of_subset hSB, hexp]
  have hcost : 2 ^ k + (B.card - S.card) = cost B.card k := by
    have hle := card_le_card hSB
    unfold cost
    omega
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  have hPpos : 0 < P.card := by omega
  have hQpos : 0 < Q.card := by omega
  have hpLaw := uniform_law hP hPpos
  have hqLaw := uniform_law hQ hQpos
  have hpSupp := uniform_support hP hPpos
  have hqSupp := uniform_support hQ hQpos
  refine ⟨uniform P, uniform Q, hpLaw, hqLaw, ?_, ?_, ?_,
    hpSupp ▸ hsumP.trans hcost, hqSupp ▸ hsumQ.trans hcost⟩
  · rw [minimal_iff hpLaw, hpSupp]
    refine ⟨?_, ?_⟩
    · simp [uniform]
    · intro H hH
      obtain ⟨i, hi, rfl⟩ := mem_singles.mp hH
      by_cases h : i ∈ S
      · exact mem_union_left _ (mem_oddPart.mpr ⟨singleton_subset_iff.mpr h, by simp⟩)
      · exact mem_union_right _ (mem_singles.mpr ⟨i, mem_sdiff.mpr ⟨hi, h⟩, rfl⟩)
  · rw [pass_full]
    have hmem : ∅ ∈ Q := mem_union_left _ (mem_evenPart.mpr ⟨empty_subset _, by simp⟩)
    have hreal : 0 < (Q.card : ℝ) := by exact_mod_cast hQpos
    simp [uniform, hmem, hreal]
  · exact uniform_core_match hS hP hQ (hsumP.trans hsumQ.symm)

end
end ConstrainedZeta.Hidden.B5

