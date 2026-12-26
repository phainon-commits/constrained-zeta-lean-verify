import Analysis.HiddenMarginals
import Analysis.HiddenHits
import Analysis.HiddenGame

/-!
# Volume 2B, §1. Hidden short certificates

B1 holds for every prescribed hidden set. B2 quantifies over arbitrary
randomized maps on the observable table, with success measured by actual
hitting of the positive-mass failure blocks. No certificate oracle is supplied.
-/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

variable {U R : Labels} {b k s : ℕ}

theorem hard_empty {p : Law} (hp : IsLaw (U.powersetCard b) p) :
    hard U b p [] = 1 := by
  simpa [hard, pattern] using hp.2

/-- B1, including a test at the very next order that separates the laws. -/
theorem b1_hidden_short_proof (hu : U.card = 2*b) (hk : 1 ≤ k) (hb : k+1 ≤ b)
    (hR : R ∈ U.powersetCard (k+1)) :
    IsLaw (U.powersetCard b) (longMass b) ∧
    IsLaw (U.powersetCard b) (shortMass b (k+1) R) ∧
    report U b k (shortMass b (k+1) R) = report U b k (longMass b) ∧
    (∀ I O : Labels, I ⊆ U → O ⊆ U → I.card + O.card ≤ k →
      pattern U b (shortMass b (k+1) R) I O = pattern U b (longMass b) I O) ∧
    (∀ S : List ℕ, (∀ x ∈ S, x ∈ U) → S.length ≤ k →
      hard U b (shortMass b (k+1) R) S = hard U b (longMass b) S) ∧
    Hits U b (shortMass b (k+1) R) R ∧
    Shortest U b (shortMass b (k+1) R) (k+1) ∧
    Shortest U b (longMass b) (b+1) ∧
    hard U b (shortMass b (k+1) R) R.toList = 0 ∧
    hard U b (longMass b) R.toList ≠ 0 := by
  obtain ⟨hRU, hRc⟩ := mem_powersetCard.mp hR
  have hL : IsLaw (U.powersetCard b) (longMass b) :=
    ⟨fun H _ => (long_pos b H).le, long_normalized hu⟩
  have hT : IsLaw (U.powersetCard b) (shortMass b (k+1) R) :=
    ⟨fun _ _ => short_nonneg hb hRc, short_normalized hu (by omega) hb hR⟩
  have hit : Hits U b (shortMass b (k+1) R) R :=
    (short_hits_iff hu (by omega) hb hR hRU).mpr (.inr (.inl (Subset.refl R)))
  refine ⟨hL, hT, report_eq hu hb hR (by omega),
    fun _ _ hi ho hn => all_patterns_equal hu hb hR hi ho (by omega),
    fun S hs hn => hard_eq hu hb hR S hs (by omega), hit,
    shortest_short hu (by omega) hb hR, shortest_long hu (by omega), ?_, ?_⟩
  · exact (hard_zero_iff_hits hT _).mpr (by simpa using hit)
  · rw [Ne, hard_zero_iff_hits hL, toList_toFinset, long_hits_iff hu hRU]
    omega

abbrev Algorithm := Table → Law

/-- The output distribution must be legal on every promised input. -/
def Legal (U : Labels) (b k s : ℕ) (A : Algorithm) : Prop :=
  ∀ R ∈ U.powersetCard (k+1),
    IsLaw (outputs U s) (A (report U b k (shortMass b (k+1) R)))

def success (U : Labels) (b k s : ℕ) (A : Algorithm) (R : Labels) : ℝ := by
  classical
  exact ∑ S ∈ outputs U s, if Hits U b (shortMass b (k+1) R) S then
    A (report U b k (shortMass b (k+1) R)) S else 0

/-- A single output law works for every hidden location. -/
theorem success_eq_score (hu : U.card = 2*b) (hk : 1 ≤ k) (hb : k+1 ≤ b)
    (A : Algorithm) (hR : R ∈ U.powersetCard (k+1)) :
    success U b k s A R = score U b (k+1) s (A (report U b k (longMass b))) R := by
  classical
  unfold success score
  rw [report_eq hu hb hR (by omega : k < k+1)]
  apply sum_congr rfl
  intro S hS
  have hSU := mem_powerset.mp (mem_filter.mp hS).1
  have hw := short_hits_iff hu (by omega) hb hR hSU
  by_cases h : Win b (k+1) R S
  · simp [h, hw.mpr h]
  · simp [h, hw.not.mpr h]

def guarantees (U : Labels) (b k s : ℕ) : Set ℝ :=
  {v | ∃ A : Algorithm, Legal U b k s A ∧
    ∀ R ∈ U.powersetCard (k+1), v ≤ success U b k s A R}

/-- B2. The supremum of worst-case success probabilities is a maximum. -/
theorem b2_minimax (hu : U.card = 2*b) (hk : 1 ≤ k) (hb : k+1 ≤ b) :
    IsGreatest (guarantees U b k s) (value b (k+1) s) := by
  constructor
  · obtain ⟨hp, hw⟩ := minimax_attained (s := s) hu (by omega) hb
    refine ⟨fun _ => uniformOutputs U s, fun _ _ => hp, ?_⟩
    intro R hR
    rw [success_eq_score hu hk hb _ hR]
    exact (hw R hR).ge
  · rintro v ⟨A, hA, hv⟩
    obtain ⟨T, ht, hn⟩ := exists_subset_card_eq (show k+1 ≤ U.card by omega)
    have hT := mem_powersetCard.mpr ⟨ht, hn⟩
    have hp := hA T hT
    rw [report_eq hu hb hT (by omega : k < k+1)] at hp
    obtain ⟨R, hR, hw⟩ := minimax_upper hu (by omega) hb _ hp
    exact (hv R hR).trans ((success_eq_score hu hk hb _ hR).le.trans hw)

theorem value_below_hidden {r : ℕ} (hb : r ≤ b) (hs : s < r) :
    value b r s = 0 := by
  simp [value, show ¬ b < s by omega, Nat.choose_eq_zero_of_lt hs]

private theorem twice_choose_lt {r : ℕ} (hr : 2 ≤ r) (hb : r ≤ b) :
    2 * b.choose r < (2*b).choose r := by
  have step : (b-1).choose (r-1) < (2*b-1).choose (r-1) := by
    have h := Nat.choose_pos (show r-2 ≤ b-1 by omega)
    have hp := Nat.choose_succ_succ (b-1) (r-2)
    rw [show (b-1).succ = b by omega, show (r-2).succ = r-1 by omega] at hp
    exact lt_of_lt_of_le (show (b-1).choose (r-1) < b.choose (r-1) by omega)
      (Nat.choose_le_choose _ (by omega))
  have f := Nat.add_one_mul_choose_eq (b-1) (r-1)
  have g := Nat.add_one_mul_choose_eq (2*b-1) (r-1)
  rw [show b-1+1 = b by omega, show r-1+1 = r by omega] at f
  rw [show 2*b-1+1 = 2*b by omega, show r-1+1 = r by omega] at g
  have h := Nat.mul_lt_mul_of_pos_left step (show 0 < 2*b by omega)
  rw [g, mul_assoc, f, ← mul_assoc] at h
  exact lt_of_mul_lt_mul_right h (Nat.zero_le _)

/-- Even the additional disjoint winning sets cannot guarantee success at s=b. -/
theorem certainty_iff (hu : U.card = 2*b) (hk : 1 ≤ k) (hb : k+1 ≤ b) :
    1 ∈ guarantees U b k s ↔ b < s := by
  have opt := b2_minimax (s := s) hu hk hb
  constructor
  · intro h
    by_contra hn
    have bound := opt.2 h
    have lt : 2 * s.choose (k+1) < (2*b).choose (k+1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.choose_le_choose _ (le_of_not_gt hn)))
        (twice_choose_lt (by omega) hb)
    have hs : 2 * (s.choose (k+1) : ℝ) < ((2*b).choose (k+1) : ℝ) := by
      exact_mod_cast lt
    have hd : 0 < ((2*b).choose (k+1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k+1 ≤ 2*b by omega)
    rw [value, if_neg hn, div_mul_eq_mul_div, le_div_iff₀ hd] at bound
    split at bound <;> linarith [Nat.cast_nonneg (α := ℝ) (s.choose (k+1))]
  · intro h
    simpa [value, h] using opt.1

/-- The manuscript's 100-label example as a claim about actual algorithms. -/
theorem hundred_labels (hu : U.card = 100) :
    IsGreatest (guarantees U 50 3 4) (1 / 3921225) ∧
    (∀ s : ℕ, 1 ∈ guarantees U 50 3 s ↔ 51 ≤ s) := by
  have h : (100 : ℕ).choose 4 = 3921225 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    -- Reduce only the four factors, without generating new factorial equations.
    rfl
  refine ⟨?_, fun s => certainty_iff (k := 3) (b := 50) hu (by decide) (by decide)⟩
  have opt := b2_minimax (b := 50) (k := 3) (s := 4) hu (by decide) (by decide)
  have hv : value 50 4 4 = 1 / 3921225 := by
    unfold value
    rw [show 2*50 = 100 by decide, h]
    norm_num
  exact hv ▸ opt

end
end ConstrainedZeta.Hidden
