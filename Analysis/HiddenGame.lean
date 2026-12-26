import Analysis.HiddenModel

/-!
# Volume 2B §1: the finite minimax identity

The uniform hidden set bounds every randomized output law. The uniform law
on outputs of the largest permitted size attains the bound.
-/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open Finset
noncomputable section

private def multiplicity (b r t : ℕ) : ℕ :=
  t.choose r * (if t = b ∧ Even r then 2 else 1)

private theorem multiplicity_mono {b r t s : ℕ} (hts : t ≤ s) (hs : s ≤ b) :
    multiplicity b r t ≤ multiplicity b r s := by
  by_cases h : t = b ∧ Even r
  · have htb := h.1
    have hts' : t = s := by omega
    rw [hts']
  · rw [multiplicity, if_neg h, Nat.mul_one]
    have hchoose : t.choose r ≤ s.choose r := Nat.choose_mono r hts
    exact hchoose.trans (by unfold multiplicity; split <;> omega)

private theorem card_filter_or_of_exclusive
    (D : Finset Labels) (P Q : Labels → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ A ∈ D, P A → ¬ Q A) :
    (D.filter fun A => P A ∨ Q A).card = (D.filter P).card + (D.filter Q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun A hA hA' =>
    h A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hA').2

private theorem card_disjoint_powerset (U A : Labels) (t : ℕ) (hA : A ⊆ U) :
    ((U.powersetCard t).filter fun B => Disjoint B A).card = (U.card - A.card).choose t := by
  have h : ((U.powersetCard t).filter fun B => Disjoint B A) = (U \ A).powersetCard t := by
    ext B
    simp [Finset.subset_sdiff, and_left_comm, and_comm]
  rw [h, Finset.card_powersetCard, Finset.card_sdiff_of_subset hA]

private theorem not_disjoint_of_nonempty_subset {A B : Labels} (hA : A.Nonempty)
    (hAB : A ⊆ B) : ¬ Disjoint A B := by
  obtain ⟨i, hi⟩ := hA
  intro hd
  exact Finset.disjoint_left.mp hd hi (hAB hi)

/-- For a fixed output, count winning hidden sets by containment and disjointness. -/
private theorem card_winning_hidden {U S : Labels} {b r : ℕ}
    (hu : U.card = 2 * b) (hr : 0 < r) (hS : S ⊆ U) (hSb : S.card ≤ b) :
    ((U.powersetCard r).filter fun R => Win b r R S).card = multiplicity b r S.card := by
  by_cases hbonus : S.card = b ∧ Even r
  · have hfilter : ((U.powersetCard r).filter fun R => Win b r R S) =
        (U.powersetCard r).filter (fun R => R ⊆ S ∨ Disjoint R S) := by
      ext R
      simp [Win, hbonus.1, hbonus.2, disjoint_comm]
    have hcontains : (U.powersetCard r).filter (fun R => R ⊆ S) = S.powersetCard r := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hS, h.2⟩, h.1⟩⟩
    rw [hfilter, card_filter_or_of_exclusive, hcontains, Finset.card_powersetCard,
      card_disjoint_powerset U S r hS, multiplicity, if_pos hbonus]
    · have hc : U.card - S.card = S.card := by
        have hb := hbonus.1
        omega
      rw [hc, Nat.mul_two]
    · intro R hR hRS
      have hRcard := (Finset.mem_powersetCard.mp hR).2
      exact not_disjoint_of_nonempty_subset (Finset.card_pos.mp (hRcard ▸ hr)) hRS
  · have hfilter : ((U.powersetCard r).filter fun R => Win b r R S) =
        S.powersetCard r := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Win, not_lt.mpr hSb,
        false_or, ← and_assoc, hbonus, false_and, or_false]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hS, h.2⟩, h.1⟩⟩
    rw [hfilter, Finset.card_powersetCard, multiplicity, if_neg hbonus, Nat.mul_one]

private theorem mem_outputs_iff {U S : Labels} {s : ℕ} :
    S ∈ outputs U s ↔ S ⊆ U ∧ S.card ≤ s := by
  simp [outputs]

private theorem weighted_indicator_sum (D : Finset Labels) (P : Labels → Prop)
    [DecidablePred P] (c : ℝ) :
    (∑ A ∈ D, if P A then c else 0) = ((D.filter P).card : ℝ) * c := by
  rw [← Finset.sum_filter]
  simp

private theorem sum_score_le_one {U : Labels} {b r s : ℕ} {p : Law}
    (hp : IsLaw (outputs U s) p) (R : Labels) : score U b r s p R ≤ 1 := by
  rw [score, ← hp.2]
  apply Finset.sum_le_sum
  intro S hS
  by_cases h : Win b r R S <;> simp [h, hp.1 S hS]

private theorem card_mul_value {U : Labels} {b r s : ℕ} (hu : U.card = 2 * b)
    (hrb : r ≤ b) (hs : s ≤ b) :
    (U.powersetCard r).card * value b r s = (multiplicity b r s : ℝ) := by
  have hden : (((2 * b).choose r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : r ≤ 2 * b))
  rw [Finset.card_powersetCard, hu, value, if_neg (not_lt.mpr hs)]
  unfold multiplicity
  split <;> push_cast <;> field_simp

/-- Every output law has a hidden set on which its success is at most the stated value. -/
theorem minimax_upper {U : Labels} {b r s : ℕ} (hu : U.card = 2 * b) (hr : 2 ≤ r)
    (hb : r ≤ b) (p : Law) (hp : IsLaw (outputs U s) p) :
    ∃ R ∈ U.powersetCard r, score U b r s p R ≤ value b r s := by
  have hD : (U.powersetCard r).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  by_cases hbs : b < s
  · obtain ⟨R, hR⟩ := hD
    exact ⟨R, hR, by simpa [value, hbs] using sum_score_le_one hp R⟩
  · have hsb : s ≤ b := by omega
    have hsum : (∑ R ∈ U.powersetCard r, score U b r s p R) ≤
        (multiplicity b r s : ℝ) := by
      simp only [score]
      rw [Finset.sum_comm]
      calc
        (∑ S ∈ outputs U s, ∑ R ∈ U.powersetCard r, if Win b r R S then p S else 0)
            ≤ ∑ S ∈ outputs U s, (multiplicity b r s : ℝ) * p S := by
          apply Finset.sum_le_sum
          intro S hS
          obtain ⟨hSU, hSs⟩ := mem_outputs_iff.mp hS
          rw [weighted_indicator_sum, card_winning_hidden hu (by omega) hSU (hSs.trans hsb)]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast multiplicity_mono hSs hsb) (hp.1 S hS)
        _ = (multiplicity b r s : ℝ) := by rw [← Finset.mul_sum, hp.2, mul_one]
    by_contra h
    have hlt : ∀ R ∈ U.powersetCard r, value b r s < score U b r s p R := by
      intro R hR
      exact lt_of_not_ge fun hscore => h ⟨R, hR, hscore⟩
    have hstrict := Finset.sum_lt_sum_of_nonempty hD hlt
    rw [Finset.sum_const, nsmul_eq_mul, card_mul_value hu hb hsb] at hstrict
    exact (not_lt_of_ge hsum) hstrict

/-- For a fixed hidden set, the number of winning outputs of any given
size depends only on the size of the hidden set. -/
private theorem card_winning_outputs {U R : Labels} {b r t : ℕ}
    (hr : 0 < r) (hR : R ∈ U.powersetCard r) (htb : t ≤ b) :
    ((U.powersetCard t).filter fun S => Win b r R S).card =
      (if r ≤ t then (U.card - r).choose (t - r) else 0) +
      (if t = b ∧ Even r then (U.card - r).choose t else 0) := by
  obtain ⟨hRU, hRc⟩ := Finset.mem_powersetCard.mp hR
  have hcontains : ((U.powersetCard t).filter (R ⊆ ·)).card =
      if r ≤ t then (U.card - r).choose (t - r) else 0 := by
    by_cases hrt : r ≤ t
    · rw [if_pos hrt, Finset.card_filter_powersetCard_subset R U t hRU
        (hRc.symm ▸ hrt), hRc]
    · rw [if_neg hrt, Finset.card_eq_zero]
      refine Finset.filter_false_of_mem fun S hS hRS => hrt ?_
      simpa only [hRc, (Finset.mem_powersetCard.mp hS).2] using Finset.card_le_card hRS
  by_cases hbonus : t = b ∧ Even r
  · have hfilter : ((U.powersetCard t).filter fun S => Win b r R S) =
        (U.powersetCard t).filter (fun S => R ⊆ S ∨ Disjoint S R) := by
      apply Finset.filter_congr
      intro S hS
      simp [Win, (Finset.mem_powersetCard.mp hS).2, hbonus.1, hbonus.2]
    rw [hfilter, card_filter_or_of_exclusive, hcontains, if_pos hbonus,
      card_disjoint_powerset U R t hRU, hRc]
    intro S _ hRS hdis
    exact not_disjoint_of_nonempty_subset
      (Finset.card_pos.mp (hRc ▸ hr)) hRS hdis.symm
  · have hfilter : ((U.powersetCard t).filter fun S => Win b r R S) =
        (U.powersetCard t).filter (R ⊆ ·) := by
      apply Finset.filter_congr
      intro S hS
      simp only [Win, (Finset.mem_powersetCard.mp hS).2, not_lt.mpr htb, false_or,
        ← and_assoc, hbonus, false_and, or_false]
    rw [hfilter, hcontains, if_neg hbonus, Nat.add_zero]

/-- Uniform mass on the outputs having the largest permitted cardinality. -/
def uniformOutputs (U : Labels) (s : ℕ) : Law := fun S =>
  if S ∈ U.powersetCard (min s U.card) then
    1 / ((U.powersetCard (min s U.card)).card : ℝ)
  else 0

/-- The uniform law attains the stated value on every hidden set. -/
theorem minimax_attained {U : Labels} {b r s : ℕ} (hu : U.card = 2 * b) (hr : 2 ≤ r)
    (hb : r ≤ b) :
    IsLaw (outputs U s) (uniformOutputs U s) ∧
      ∀ R ∈ U.powersetCard r, score U b r s (uniformOutputs U s) R = value b r s := by
  let t := min s U.card
  let T := U.powersetCard t
  have hsub : T ⊆ outputs U s := by
    intro S hS
    obtain ⟨hSU, hSt⟩ := Finset.mem_powersetCard.mp hS
    exact mem_outputs_iff.mpr ⟨hSU, hSt ▸ min_le_left s U.card⟩
  have hT : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr
      (Finset.powersetCard_nonempty.mpr (min_le_right s U.card)))
  let mass := 1 / (T.card : ℝ)
  have hmass : (∑ _S ∈ T, mass) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp [mass]
    field_simp
  have huniform : ∀ S : Labels, uniformOutputs U s S = if S ∈ T then mass else 0 := by
    intro S
    rfl
  have hscore : ∀ R : Labels, score U b r s (uniformOutputs U s) R =
      ∑ S ∈ T, if Win b r R S then mass else 0 := by
    intro R
    unfold score
    calc
      _ = ∑ S ∈ T, if Win b r R S then uniformOutputs U s S else 0 := by
        exact (Finset.sum_subset hsub fun S _ hST => by simp [huniform, hST]).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S hST
        simp [huniform, hST]
  constructor
  · constructor
    · intro S _
      rw [huniform]
      split
      · dsimp [mass]
        positivity
      · exact le_rfl
    · calc
        _ = ∑ S ∈ T, uniformOutputs U s S := by
          exact (Finset.sum_subset hsub fun S _ hST => by simp [huniform, hST]).symm
        _ = 1 := by
          rw [← hmass]
          apply Finset.sum_congr rfl
          intro S hST
          simp [huniform, hST]
  · intro R hR
    by_cases hbs : b < s
    · have hbt : b < t := Nat.lt_min.mpr ⟨hbs, by omega⟩
      rw [value, if_pos hbs, hscore R, ← hmass]
      apply Finset.sum_congr rfl
      intro S hST
      have hSt := (Finset.mem_powersetCard.mp hST).2
      have hw : Win b r R S := Or.inl (hSt ▸ hbt)
      rw [if_pos hw]
    · have hsb : s ≤ b := by omega
      have ht : t = s := min_eq_left (by omega)
      have hrow : ∀ R' ∈ U.powersetCard r,
          score U b r s (uniformOutputs U s) R' = score U b r s (uniformOutputs U s) R := by
        intro R' hR'
        simp only [hscore, weighted_indicator_sum, T]
        rw [card_winning_outputs (by omega) hR' (ht ▸ hsb),
          card_winning_outputs (by omega) hR (ht ▸ hsb)]
      have hsum : (∑ R' ∈ U.powersetCard r, score U b r s (uniformOutputs U s) R') =
          (multiplicity b r s : ℝ) := by
        simp only [hscore]
        rw [Finset.sum_comm]
        calc
          _ = ∑ _S ∈ T, (multiplicity b r s : ℝ) * mass := by
            apply Finset.sum_congr rfl
            intro S hST
            obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hST
            rw [weighted_indicator_sum, card_winning_hidden hu (by omega) hSU (hSc ▸ ht ▸ hsb),
              hSc, ht]
          _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
      have hD : ((U.powersetCard r).card : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr
          (Finset.powersetCard_nonempty.mpr (by omega)))
      apply mul_left_cancel₀ hD
      calc
        _ = ∑ R' ∈ U.powersetCard r, score U b r s (uniformOutputs U s) R' := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun R' hR' => (hrow R' hR').symm
        _ = (multiplicity b r s : ℝ) := hsum
        _ = _ := (card_mul_value hu hb hsb).symm

end
end ConstrainedZeta.Hidden