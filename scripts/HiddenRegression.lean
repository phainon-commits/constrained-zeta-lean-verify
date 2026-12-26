import Analysis.HiddenShortProof

open Finset
open ConstrainedZeta.Hidden

-- An even hidden set disjoint from a half-universe output gives a certificate.
example : Hits (range 4) 2 (shortMass 2 2 {0, 1}) {2, 3} := by
  exact (short_hits_iff (U := range 4) (R := {0, 1}) (S := {2, 3}) (b := 2) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

-- The odd endpoint has positive mass, so its complement fails to hit it.
example : ¬ Hits (range 6) 3 (shortMass 3 3 {0, 1, 2}) {3, 4, 5} := by
  exact (short_hits_iff (U := range 6) (R := {0, 1, 2}) (S := {3, 4, 5}) (b := 3) (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)).not.mpr (by decide)

-- The even endpoint exception requires a half-universe output.
example : ¬ Hits (range 6) 3 (shortMass 3 2 {0, 1}) {3, 4} := by
  exact (short_hits_iff (U := range 6) (R := {0, 1}) (S := {3, 4}) (b := 3) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).not.mpr (by decide)

-- Joint tests may require simultaneous success and failure of different labels.
example : pattern (range 6) 3 (shortMass 3 3 {0,1,2}) {0} {4} =
    pattern (range 6) 3 (longMass 3) {0} {4} :=
  all_patterns_equal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- A repeated label is still an admissible hard query.
example : hard (range 6) 3 (shortMass 3 3 {0,1,2}) [0,0] =
    hard (range 6) 3 (longMass 3) [0,0] :=
  hard_eq (by decide) (by decide) (by decide) _ (by simp) (by decide)

-- The models agree through order 1 and separate on the hidden pair.
example : report (range 4) 2 1 (shortMass 2 2 {0,1}) = report (range 4) 2 1 (longMass 2) ∧
    hard (range 4) 2 (shortMass 2 2 {0,1}) [0,1] = 0 ∧
    hard (range 4) 2 (longMass 2) [0,1] ≠ 0 := by
  obtain ⟨hl, hs, heq, _, _, hit, _⟩ :=
    b1_hidden_short_proof (U := range 4) (R := {0,1}) (b := 2) (k := 1)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨heq, (hard_zero_iff_hits hs _).mpr (by simpa using hit), ?_⟩
  rw [Ne, hard_zero_iff_hits hl, long_hits_iff (by decide) (by decide)]
  decide

-- The table never leaks the separating query.
example : report (range 4) 2 1 (longMass 2) ∅ {0,1} = 0 := by
  exact if_neg (by decide)

-- The size threshold, both parities at half, and oversized budgets.
example : value 4 3 2 = 0 := value_below_hidden (by decide) (by decide)
example : value 2 2 2 = 1/3 := by
  unfold value
  rw [if_neg (by decide), if_pos (by decide)]
  norm_num [Nat.choose]
example : value 3 3 3 = 1/20 := by
  unfold value
  rw [if_neg (by decide), if_neg (by decide)]
  norm_num [Nat.choose]
example : IsGreatest (guarantees (range 4) 2 1 9) 1 := by
  simpa [value] using b2_minimax (U := range 4) (b := 2) (k := 1) (s := 9)
    (by decide) (by decide) (by decide)

example : IsGreatest (guarantees (range 100) 50 3 4) (1 / 3921225) ∧
    1 ∉ guarantees (range 100) 50 3 50 ∧ 1 ∈ guarantees (range 100) 50 3 51 := by
  obtain ⟨h, h'⟩ := hundred_labels (U := range 100) (card_range _)
  exact ⟨h, (h' 50).not.mpr (by decide), (h' 51).mpr le_rfl⟩
