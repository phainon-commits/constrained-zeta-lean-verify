import Analysis.B5Inversion
import Analysis.B5Count

/-! The support bound and the forced orientation of an extremal core. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {B S : Labels} {p q : Law} {k : ℕ} {a : ℝ}

theorem parity_cover (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q)
    (he : ∀ T ⊆ S, signedDiff B p q S T = a) :
    (0 < a → oddPart S ⊆ (support B p).image (fun H => H ∩ S)) ∧
    (a < 0 → evenPart S ⊆ (support B p).image (fun H => H ∩ S)) ∧
    (0 < a → evenPart S ⊆ (support B q).image (fun H => H ∩ S)) := by
  refine ⟨?_,?_,?_⟩
  · intro ha T ht
    obtain ⟨hs,ho⟩ := mem_oddPart.mp ht
    have eq := he T hs
    rw [signedDiff,ho.neg_one_pow] at eq
    exact mem_image.mpr ((atom_pos_iff hp).mp (by linarith [atom_nonneg hq S T]))
  · intro ha T ht
    obtain ⟨hs,ho⟩ := mem_evenPart.mp ht
    have eq := he T hs
    rw [signedDiff,ho.neg_one_pow] at eq
    exact mem_image.mpr ((atom_pos_iff hp).mp (by linarith [atom_nonneg hq S T]))
  · intro ha T ht
    obtain ⟨hs,ho⟩ := mem_evenPart.mp ht
    have eq := he T hs
    rw [signedDiff,ho.neg_one_pow] at eq
    exact mem_image.mpr ((atom_pos_iff hq).mp (by linarith [atom_nonneg hp S T]))

/-- The second model need not satisfy any support bound. -/
theorem lower (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q)
    (hmin : Minimal B p) (hpass : 0 < pass B q B) (hm : Match B k p q) :
    k+1 ≤ B.card ∧ cost B.card k ≤ (support B p).card := by
  obtain ⟨S,hs,hk,hn,he⟩ := first_difference (hmin.1.trans_lt hpass).ne hm
  have cov := parity_cover hp hq (S := S) (fun _ => signed_constant he)
  refine ⟨hk.trans (card_le_card hs), cost_le_card hs hk ((minimal_iff hp).mp hmin).2 ?_⟩
  rcases hn.lt_or_gt with h|h
  · exact Or.inl (cov.1 (sub_pos.mpr h))
  · exact Or.inr (cov.2.1 (sub_neg.mpr h))

structure Core (B S : Labels) (p q : Law) (k : ℕ) (a : ℝ) : Prop where
  sub : S ⊆ B
  size : S.card = k+1
  pos : 0 < a
  diff : ∀ T ⊆ S, signedDiff B p q S T = a
  single : singles B ⊆ support B p
  image : (support B p \ singles (B \ S)).image (fun H => H ∩ S) = oddPart S
  inj : Set.InjOn (fun H => H ∩ S) ↑(support B p \ singles (B \ S))

theorem core_exists (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q)
    (hmin : Minimal B p) (hpass : 0 < pass B q B) (hm : Match B k p q)
    (hk3 : 3 ≤ k) (hc : (support B p).card ≤ cost B.card k) :
    ∃ S a, Core B S p q k a := by
  obtain ⟨S,hs,hk,hn,he⟩ := first_difference (hmin.1.trans_lt hpass).ne hm
  have ht := ((minimal_iff hp).mp hmin).2
  have cov := parity_cover hp hq (S := S) (fun _ => signed_constant he)
  have ha : 0 < pass B q S - pass B p S := by
    rcases hn.lt_or_gt with h|h
    · exact sub_pos.mpr h
    · exact (not_even_at_cost hs hk ht hk3 hc (cov.2.1 (sub_neg.mpr h))).elim
  obtain ⟨hsize,himage,hinj⟩ := odd_cover_at_cost hs hk ht (cov.1 ha) hk3 hc
  exact ⟨S,_,hs,hsize,ha,fun _ => signed_constant he,ht,himage,hinj⟩

end
end ConstrainedZeta.Hidden.B5
