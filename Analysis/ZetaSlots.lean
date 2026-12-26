import Analysis.HiddenShortProof

/-! Exact integer replication of the two finite probability laws. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

structure Slots {N : ℕ} (D : Finset Labels) (p : Law) (A : Fin N → Labels) : Prop where
  size : 0 < N
  mem : ∀ j, A j ∈ D
  sum : ∀ f : Labels → ℝ, ∑ j, f (A j) = (N:ℝ) * ∑ H ∈ D, p H * f H

private theorem replicateLaw {N : ℕ} {D : Finset Labels} {p : Law}
    (hp : IsLaw D p) (hN : 0 < N) (q : Labels → ℚ)
    (hq : ∀ H, (q H : ℝ) = p H) (hd : ∀ H ∈ D, (q H).den ∣ N) :
    ∃ A : Fin N → Labels, Slots D p A := by
  let m (H : Labels) := (q H).num.toNat * (N / (q H).den)
  have hm (H) (hH : H ∈ D) : (m H : ℝ) = N * p H := by
    have hn := hp.1 H hH
    rw [← hq] at hn ⊢
    have hi := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hn)
    have hdiv : ((N / (q H).den : ℕ) : ℝ) * ((q H).den : ℝ) = N := by
      exact_mod_cast Nat.div_mul_cancel (hd H hH)
    have hz : ((q H).den : ℝ) ≠ 0 := by exact_mod_cast (q H).den_pos.ne'
    have he : (((q H).num.toNat : ℕ) : ℝ) = (q H).num := by exact_mod_cast Int.toNat_of_nonneg hi
    rw [Rat.cast_def, ← mul_div_assoc, eq_div_iff hz]
    unfold m
    rw [Nat.cast_mul, he]
    rw [mul_assoc, hdiv, mul_comm]
  let T := Σ H : D, Fin (m H)
  have sumT (f : Labels → ℝ) : ∑ t : T, f t.1 = (N:ℝ) * ∑ H ∈ D, p H * f H := by
    rw [Fintype.sum_sigma, sum_subtype D (fun _ => Iff.rfl) (fun H => p H * f H), mul_sum]
    refine sum_congr rfl fun H _ => ?_
    simp [hm H H.property, mul_assoc]
  have card : Fintype.card T = N := by
    have h := sumT (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, hp.2] at h
    exact_mod_cast h
  let e : Fin N ≃ T := (Fintype.equivFinOfCardEq card).symm
  exact ⟨fun i => (e i).1, hN, fun i => (e i).1.property,
    fun f => (Fintype.sum_equiv e _ (fun t => f t.1) (fun _ => rfl)).trans (sumT f)⟩

theorem common_slots {U R : Labels} {b k : ℕ} (hu : U.card = 2*b) (hk : 1 ≤ k)
    (hb : k+1 ≤ b) (hR : R ∈ U.powersetCard (k+1)) :
    ∃ (N : ℕ) (A B : Fin N → Labels),
      Slots (U.powersetCard b) (shortMass b (k+1) R) A ∧
      Slots (U.powersetCard b) (longMass b) B := by
  obtain ⟨hl,hs,_⟩ := b1_hidden_short_proof hu hk hb hR
  let D := U.powersetCard b
  let p (H : Labels) : ℚ := (1 - (-1 : ℚ)^(H ∩ R).card *
    ((2*b-(k+1)).choose b : ℚ) / ((2*b-(k+1)).choose (b-(H ∩ R).card) : ℚ)) /
    ((2*b).choose b : ℚ)
  let q (_ : Labels) : ℚ := 1 / ((2*b).choose b : ℚ)
  let N := ∏ H ∈ D, (p H).den * (q H).den
  have hn : 0 < N := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun H _ =>
    mul_ne_zero (p H).den_pos.ne' (q H).den_pos.ne')
  have hd (H) (hH : H ∈ D) : (p H).den * (q H).den ∣ N :=
    dvd_prod_of_mem (fun H => (p H).den * (q H).den) hH
  obtain ⟨A,hA⟩ := replicateLaw hs hn p (by intro H; simp [p,shortMass,correction])
    (fun H h => dvd_trans (dvd_mul_right _ _) (hd H h))
  obtain ⟨B,hB⟩ := replicateLaw hl hn q (by intro H; simp [q,longMass])
    (fun H h => dvd_trans (dvd_mul_left _ _) (hd H h))
  exact ⟨N,A,B,hA,hB⟩

theorem Slots.hard_sum {N b : ℕ} {U : Labels} {p : Law} {A : Fin N → Labels}
    (a : Slots (U.powersetCard b) p A) (L : List ℕ) :
    (∑ j, if Disjoint L.toFinset (A j) then (1:ℝ) else 0) = N * hard U b p L := by
  simpa [hard,pattern,mul_ite] using a.sum (fun H => if Disjoint L.toFinset H then 1 else 0)

theorem Slots.hits_iff {N b : ℕ} {U : Labels} {p : Law} {A : Fin N → Labels}
    (a : Slots (U.powersetCard b) p A) (hp : IsLaw (U.powersetCard b) p) (S : Labels) :
    Hits U b p S ↔ ∀ j, ¬ Disjoint S (A j) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast a.size.ne'
  have hh := a.hard_sum S.toList
  rw [toList_toFinset] at hh
  have hz := hard_zero_iff_hits hp S.toList
  rw [toList_toFinset] at hz
  rw [← hz, ← mul_eq_zero_iff_left hn, ← hh, sum_eq_zero_iff_of_nonneg]
  · simp
  · intro i _
    split <;> simp

private theorem expand_marginal (U I : Labels) (b : ℕ) (p : Law) (f : Labels → ℝ) :
    ∑ H ∈ U.powersetCard b, p H * f (H ∩ I) =
    ∑ T ∈ I.powerset, pattern U b p T (I \ T) * f T := by
  simp only [pattern, sum_mul]
  rw [sum_comm (s := I.powerset)]
  refine sum_congr rfl fun H _ => ?_
  symm
  rw [sum_eq_single_of_mem (H ∩ I) (mem_powerset.mpr inter_subset_right)]
  · rw [if_pos]
    refine ⟨inter_subset_left, disjoint_left.mpr ?_⟩
    intro x hx hh
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hh,(mem_sdiff.mp hx).1⟩)
  · intro T ht hn
    rw [if_neg,zero_mul]
    rintro ⟨th,hd⟩
    apply hn
    exact Subset.antisymm (subset_inter th (mem_powerset.mp ht)) (fun x hx => by
      by_contra h
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,h⟩) (mem_inter.mp hx).1)

theorem slots_marginal {U R I : Labels} {N b k : ℕ} {A B : Fin N → Labels}
    (hu : U.card = 2*b) (hb : k+1 ≤ b) (hR : R ∈ U.powersetCard (k+1))
    (a : Slots (U.powersetCard b) (shortMass b (k+1) R) A)
    (c : Slots (U.powersetCard b) (longMass b) B)
    (hi : I ⊆ U) (hc : I.card ≤ k) (f : Labels → ℝ) :
    ∑ j, f (A j ∩ I) = ∑ j, f (B j ∩ I) := by
  rw [a.sum (fun H => f (H ∩ I)), c.sum (fun H => f (H ∩ I)),
    expand_marginal, expand_marginal]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have ht := mem_powerset.mp hT
  have he := card_sdiff_of_subset ht
  have hl := card_le_card ht
  rw [all_patterns_equal hu hb hR (ht.trans hi) (sdiff_subset.trans hi) (by omega)]

end
end ConstrainedZeta.Hidden
