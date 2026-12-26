import Analysis.B5Rigidity
import Analysis.B5Sharp
import Analysis.B5Projection
import Analysis.B5Fano

/-! Volume II, B5. Here p denotes the excluding law ν, q the alternative μ.
Only the projected mass function on B matters. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {B S : Labels} {p q : Law} {k : ℕ}

/-- The minimum support size is attained simultaneously for every feasible
certificate length. -/
theorem exact_cost (B : Labels) (k : ℕ) :
    (∀ p q : Law, IsLaw B.powerset p → IsLaw B.powerset q → Minimal B p →
      0 < pass B q B → Match B k p q →
      k+1 ≤ B.card ∧ cost B.card k ≤ (support B p).card) ∧
    (k+1 ≤ B.card → ∃ p q : Law, IsLaw B.powerset p ∧ IsLaw B.powerset q ∧
      Minimal B p ∧ 0 < pass B q B ∧ Match B k p q ∧
      (support B p).card = cost B.card k ∧ (support B q).card = cost B.card k) := by
  refine ⟨fun _ _ => lower,fun hk => ?_⟩
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq hk
  exact sharp hs he

theorem no_ambiguity (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q)
    (hmin : Minimal B p) (hm : Match B k p q)
    (hc : (support B p).card < cost B.card k) : pass B q B = 0 := by
  exact le_antisymm (le_of_not_gt (fun h => hc.not_ge (lower hp hq hmin h hm).2))
    (atom_nonneg hq _ _)

structure Shape (B S : Labels) (p q : Law) (k : ℕ) (a : ℝ) : Prop where
  sub : S ⊆ B
  size : S.card = k+1
  positive : 0 < a
  even : ∀ T ⊆ S, Even T.card → p T = 0 ∧ q T = a
  odd : ∀ T ⊆ S, Odd T.card → 0 ≤ q T ∧ p T = a + q T
  outside : ∀ H ⊆ B, ¬ H ⊆ S → p H = q H ∧ (0 < p H ↔ H ∈ singles (B \ S))
  both : (support B q).card ≤ cost B.card k → ∀ T ⊆ S, Odd T.card → q T = 0

/-- One-sided equality allows precisely the indicated locations for common
mass. The last field rules out common odd mass under a second support cap. -/
theorem equality_structure (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q)
    (hmin : Minimal B p) (hpass : 0 < pass B q B) (hm : Match B k p q)
    (hk : 3 ≤ k) (hc : (support B p).card ≤ cost B.card k) :
    ∃ S a, Shape B S p q k a := by
  obtain ⟨S,a,c⟩ := core_exists hp hq hmin hpass hm hk hc
  refine ⟨S,a,c.sub,c.size,c.pos,?_,?_,fun _ => c.off_core hp hq hk hm,?_⟩
  · intro T ht he
    have eq := c.raw_diff hp hq hk hm ht
    rw [he.neg_one_pow] at eq
    have h0 : p T = 0 := by
      rcases T.eq_empty_or_nonempty with rfl|hne
      · exact ((minimal_iff hp).mp hmin).1
      · exact le_antisymm (le_of_not_gt (fun h =>
          c.no_even hne he (mem_support.mpr ⟨ht.trans c.sub,h⟩)
            (inter_eq_left.mpr ht))) (hp.1 _ (mem_powerset.mpr (ht.trans c.sub)))
    exact ⟨h0,by linarith⟩
  · intro T ht ho
    have eq := c.raw_diff hp hq hk hm ht
    rw [ho.neg_one_pow] at eq
    exact ⟨hq.1 _ (mem_powerset.mpr (ht.trans c.sub)),by linarith⟩
  · intro hqcost T ht ho
    have hx : singles (B \ S) ⊆ support B q := by
      intro X hX
      obtain ⟨j,hj,rfl⟩ := mem_singles.mp hX
      have hb := (mem_sdiff.mp hj).1
      have hh := c.single (mem_singles.mpr ⟨j,hb,rfl⟩)
      rwa [mem_support,← c.outside_eq hp hq hk hm hj,← mem_support]
    have he : ∅ ∈ support B q := mem_support.mpr ⟨empty_subset _,by rwa [pass_full] at hpass⟩
    have cov := (parity_cover hp hq c.diff).2.2 c.pos
    have hE := (even_cover_at_cost c.sub c.size.ge hx he cov hqcost).2
    refine le_antisymm (le_of_not_gt ?_) (hq.1 _ (mem_powerset.mpr (ht.trans c.sub)))
    intro h
    have hev := hE T (mem_support.mpr ⟨ht.trans c.sub,h⟩)
    rw [inter_eq_left.mpr ht] at hev
    exact Nat.not_even_iff_odd.mpr ho hev

end
end ConstrainedZeta.Hidden.B5
