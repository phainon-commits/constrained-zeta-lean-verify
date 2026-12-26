import Analysis.BinaryBasis
import Analysis.BinaryRobust
import Analysis.BinaryMarginals
import Analysis.BinaryAffine

/-! Volume II B §5. Certification with a known code versus a guarantee
uniform over coordinate permutations, and the affine evaluation family. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Code
open Finset
noncomputable section

variable {M X : Type} [AddCommGroup M] [Fintype X] {F : M → X → Bit} {k D K : ℕ}

omit [AddCommGroup M] in
/-- The subset formulation means exactly that every nonzero orthogonal
word has weight greater than k. -/
theorem dual_iff : DualGt F k ↔
    ∀ a : X → Bit, a ≠ 0 → (∀ u, ∑ x, a x * F u x = 0) →
      k < (univ.filter fun x => a x ≠ 0).card := by
  classical
  constructor
  · intro h a ha hz
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ha
    by_contra! hle
    obtain ⟨u,hu⟩ := h _ ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩ hle
    apply hu
    rw [sum_filter]
    refine Eq.trans ?_ (hz u)
    refine sum_congr rfl fun i _ => ?_
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (a i) with hi|hi <;> simp [hi]
  · intro h S hn hs
    let a := fun x => if x ∈ S then (1 : Bit) else 0
    obtain ⟨x,hx⟩ := hn
    have ha : a ≠ 0 := fun e => by simpa [a,hx] using congrFun e x
    have he : univ.filter (fun x => a x ≠ 0) = S := by ext; simp [a]
    by_contra! hz
    apply hs.not_gt
    rw [← he]
    refine h a ha fun u => ?_
    simpa [a,ite_mul,← sum_filter] using hz u

variable [Fintype M]

def SameCounts (F G : M → X → Bit) (k : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ k → ∀ y, nonzeroCount G S y = nonzeroCount F S y

/-- The cardinality of a binary space of dimension K is 2^K. The marginal
counts refer to the uniform law on nonzero messages with a common denominator. -/
theorem certificate_gap (hf : Binary F) (hc : Fintype.card M = 2^K)
    (hw : MinWeight F D) (hd : DualGt F k) :
    (∀ σ : Equiv.Perm X, SameCounts F (fun u x => F u (σ x)) k) ∧
    Shortest (Hits F) K ∧ Shortest (Robust F) (Fintype.card X - D + 1) :=
  ⟨fun σ S hs y => indistinguishable hf hd σ S hs y,
    shortest_hits hf hc,shortest_robust hf hw⟩

theorem affine_dual (l : ℕ) : DualGt (affine l) 3 := by
  intro S hn hs
  have h := card_pos.mpr hn
  by_cases ht : S.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ht
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    refine ⟨(0,fun j => if j = i then 1 else 0),?_⟩
    have e : ∀ a b : Bit, a ≠ b → a + b ≠ 0 := by decide
    simpa [affine,ite_mul,hxy] using e (x i) (y i) hi
  · refine ⟨(1,0),?_⟩
    have ht' : S.card = 1 ∨ S.card = 3 := by omega
    have e : ∀ x, affine l (1,0) x = 1 := by simp [affine]
    simp_rw [e,sum_const]
    rcases ht' with ht'|ht' <;> rw [ht'] <;> decide

theorem affine_gap {l : ℕ} (hl : 0 < l) :
    (∀ σ : Equiv.Perm (Fin l → Bit),
      SameCounts (affine l) (fun u x => affine l u (σ x)) 3) ∧
    Shortest (Hits (affine l)) (l+1) ∧ Shortest (Robust (affine l)) (2^l / 2 + 1) := by
  have hc : Fintype.card (Bit × (Fin l → Bit)) = 2^(l+1) := by
    simp [Bit,ZMod.card,pow_succ,mul_comm]
  have h := certificate_gap (affine_binary l) hc (affine_weight hl) (affine_dual l)
  have he : Fintype.card (Fin l → Bit) - 2^l / 2 = 2^l / 2 := by
    rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [pow_succ]
    omega
  rwa [he] at h

theorem affine_64 :
    Fintype.card (Fin 6 → Bit) = 64 ∧
    (∀ σ : Equiv.Perm (Fin 6 → Bit),
      SameCounts (affine 6) (fun u x => affine 6 u (σ x)) 3) ∧
    Shortest (Hits (affine 6)) 7 ∧ Shortest (Robust (affine 6)) 33 := by
  refine ⟨?_,affine_gap (by decide : 0 < 6)⟩
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2]
  decide

end
end ConstrainedZeta.Hidden.Code
