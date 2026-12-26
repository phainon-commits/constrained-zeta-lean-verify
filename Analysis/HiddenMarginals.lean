import Analysis.HiddenSlice
import Analysis.HiddenCancellation

/-! Complete low-order information, with the same b-subset as sample
space for both laws. Positive requirements force inclusion. Negative
requirements force exclusion. Repeated labels need only be tested once. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

def pattern (U : Labels) (b : ℕ) (p : Law) (I O : Labels) : ℝ :=
  ∑ H ∈ U.powersetCard b, if I ⊆ H ∧ Disjoint O H then p H else 0

/-- The complete observable table. Out-of-domain queries are masked so
an algorithm cannot use higher-order information through its inputs. -/
abbrev Table := Labels → Labels → ℝ

def report (U : Labels) (b k : ℕ) (p : Law) : Table :=
  fun I O => if I ⊆ U ∧ O ⊆ U ∧ I.card + O.card ≤ k
    then pattern U b p I O else 0

/-- The hard test D_S with the empty test included. -/
def hard (U : Labels) (b : ℕ) (p : Law) (S : List ℕ) : ℝ :=
  pattern U b p ∅ S.toFinset

theorem correction_vanishes {U R T : Labels} {b r : ℕ}
    (hu : U.card = 2*b) (hb : r ≤ b) (hR : R ∈ U.powersetCard r)
    (hT : T ⊆ U) (ht : T.card < r) :
    ∑ H ∈ U.powersetCard b,
      (if T ⊆ H then correction b r (H ∩ R).card else 0) = 0 := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hR
  have ho : (U \ R).card = 2*b-r := by rw [card_sdiff_of_subset hs, hu, hc]
  rw [sum_powersetCard_contains_inter_card U R T b hs hT (by omega) (by omega)
    (correction b r), ho]
  have h1 := card_sdiff_add_card_inter R T
  rw [inter_comm, hc] at h1
  have h2 := card_sdiff_add_card_inter T R
  exact sliced_correction_zero (R \ T) b r (T ∩ R).card (T \ R).card hb
    (by omega) (by omega)

theorem positive_tests_equal {U R I : Labels} {b r : ℕ}
    (hu : U.card = 2*b) (hb : r ≤ b) (hR : R ∈ U.powersetCard r)
    (hi : I ⊆ U) (hsize : I.card < r) :
    pattern U b (shortMass b r R) I ∅ = pattern U b (longMass b) I ∅ := by
  have hc := correction_vanishes hu hb hR hi hsize
  apply sub_eq_zero.mp
  unfold pattern
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (show -(∑ H ∈ U.powersetCard b,
    if I ⊆ H then correction b r (H ∩ R).card else 0) / ((2*b).choose b : ℝ) = 0
    by rw [hc, neg_zero, zero_div])
  rw [← sum_neg_distrib, Finset.sum_div]
  apply sum_congr rfl
  intro H _
  by_cases h : I ⊆ H
  · simp [h, shortMass, longMass, sub_div, neg_div]
  · simp [h]

private theorem exclude_one (U : Labels) (b : ℕ) (p : Law) (I O : Labels) (x : ℕ) :
    pattern U b p I (insert x O) = pattern U b p I O - pattern U b p (insert x I) O := by
  unfold pattern
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro H _
  by_cases h : x ∈ H <;> simp [disjoint_insert_left, insert_subset_iff, h]

/-- All labelled binary events, including mixed positive/negative assignments. -/
theorem all_patterns_equal {U R I O : Labels} {b r : ℕ}
    (hu : U.card = 2*b) (hb : r ≤ b) (hR : R ∈ U.powersetCard r)
    (hi : I ⊆ U) (ho : O ⊆ U) (hsize : I.card + O.card < r) :
    pattern U b (shortMass b r R) I O = pattern U b (longMass b) I O := by
  induction O using Finset.induction_on generalizing I with
  | empty => exact positive_tests_equal hu hb hR hi (by simpa using hsize)
  | @insert x O hx ih =>
    obtain ⟨hxu, hou⟩ := insert_subset_iff.mp ho
    rw [card_insert_of_notMem hx] at hsize
    have hh : (insert x I).card ≤ I.card + 1 := card_insert_le _ _
    rw [exclude_one, exclude_one, ih hi hou (by omega),
      ih (insert_subset_iff.mpr ⟨hxu, hi⟩) hou (by omega)]

theorem report_eq {U R : Labels} {b r k : ℕ} (hu : U.card = 2*b)
    (hb : r ≤ b) (hR : R ∈ U.powersetCard r) (hk : k < r) :
    report U b k (shortMass b r R) = report U b k (longMass b) := by
  funext I O
  unfold report
  split
  · next h => exact all_patterns_equal hu hb hR h.1 h.2.1 (lt_of_le_of_lt h.2.2 hk)
  · rfl

theorem hard_eq {U R : Labels} {b r : ℕ} (hu : U.card = 2*b)
    (hb : r ≤ b) (hR : R ∈ U.powersetCard r) (S : List ℕ)
    (hs : ∀ x ∈ S, x ∈ U) (hk : S.length < r) :
    hard U b (shortMass b r R) S = hard U b (longMass b) S := by
  apply all_patterns_equal hu hb hR (empty_subset _)
  · intro x hx
    exact hs x (List.mem_toFinset.mp hx)
  · simpa using lt_of_le_of_lt S.toFinset_card_le hk

theorem long_normalized {U : Labels} {b : ℕ} (hu : U.card = 2*b) :
    ∑ H ∈ U.powersetCard b, longMass b H = 1 := by
  have h : ((2*b).choose b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show b ≤ 2*b by omega)).ne'
  simp only [longMass, sum_const, card_powersetCard, hu, nsmul_eq_mul]
  field_simp

theorem short_normalized {U R : Labels} {b r : ℕ} (hu : U.card = 2*b)
    (hr : 0 < r) (hb : r ≤ b) (hR : R ∈ U.powersetCard r) :
    ∑ H ∈ U.powersetCard b, shortMass b r R H = 1 := by
  have h := positive_tests_equal hu hb hR (empty_subset U) (by simpa using hr)
  simpa [pattern, long_normalized hu] using h


/-- The two original hypergeometric layer formulas, before and after
removing the zero layer. This also checks the scaling of individual atoms. -/
private theorem sum_layer {U R : Labels} {b r j : ℕ} (hu : U.card = 2*b)
    (hb : r ≤ b) (hR : R ∈ U.powersetCard r) (F : ℕ → ℝ) :
    (∑ H ∈ U.powersetCard b, if (H ∩ R).card = j then F j else 0) =
      (r.choose j : ℝ) * ((2*b-r).choose (b-j) : ℝ) * F j := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hR
  have ho : (U \ R).card = 2*b-r := by rw [card_sdiff_of_subset hs, hu, hc]
  have eq := sum_powersetCard_contains_inter_card U R ∅ b hs (empty_subset U)
    (by omega) (by omega) (fun t => if t = j then F j else 0)
  simp only [empty_subset, if_true, sdiff_empty, empty_sdiff, card_empty,
    empty_inter, zero_add, Nat.sub_zero, ho, mul_ite, mul_zero] at eq
  rw [eq, ← sum_filter, ← powersetCard_eq_filter]
  calc
    _ = ∑ _ ∈ R.powersetCard j, ((2*b-r).choose (b-j) : ℝ) * F j := by
      apply sum_congr rfl
      intro A hm
      rw [(mem_powersetCard.mp hm).2, Nat.choose_symm (show b-j ≤ 2*b-r by omega)]
    _ = _ := by rw [sum_const, card_powersetCard, hc, nsmul_eq_mul, mul_assoc]

def layerMass (U R : Labels) (b j : ℕ) (p : Law) :=
  ∑ H ∈ U.powersetCard b, if (H ∩ R).card = j then p H else 0

theorem layer_formulas {U R : Labels} {b r j : ℕ} (hu : U.card = 2*b)
    (hb : r ≤ b) (hR : R ∈ U.powersetCard r) :
    layerMass U R b j (longMass b) =
      (r.choose j : ℝ) * ((2*b-r).choose (b-j) : ℝ) / ((2*b).choose b : ℝ) ∧
    layerMass U R b j (shortMass b r R) =
      (r.choose j : ℝ) * (((2*b-r).choose (b-j) : ℝ) -
        (-1 : ℝ)^j * ((2*b-r).choose b : ℝ)) / ((2*b).choose b : ℝ) := by
  constructor
  · unfold layerMass longMass
    rw [sum_layer hu hb hR (fun _ => 1 / ((2*b).choose b : ℝ))]
    ring
  · let F := fun i => (1 - correction b r i) / ((2*b).choose b : ℝ)
    refine Eq.trans ?_ ((sum_layer (j := j) hu hb hR F).trans ?_)
    · apply sum_congr rfl
      intro H _
      by_cases h : (H ∩ R).card = j <;> simp [F, shortMass, h]
    · have hn : ((2*b-r).choose (b-j) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show b-j ≤ 2*b-r by omega)).ne'
      have hd : ((2*b).choose b : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show b ≤ 2*b by omega)).ne'
      unfold F correction
      field_simp

theorem hard_zero_iff_hits {U : Labels} {b : ℕ} {p : Law}
    (hp : IsLaw (U.powersetCard b) p) (S : List ℕ) :
    hard U b p S = 0 ↔ Hits U b p S.toFinset := by
  unfold hard pattern
  simp only [empty_subset, true_and]
  have hn : ∀ H ∈ U.powersetCard b, 0 ≤ (if Disjoint S.toFinset H then p H else 0) := by
    intro H h
    split
    · exact hp.1 H h
    · exact le_rfl
  rw [sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h H hH hpos hd
    have hz := h H hH
    rw [if_pos hd] at hz
    exact hpos.ne' hz
  · intro h H hH
    split
    · next hd => exact le_antisymm (le_of_not_gt fun hpos => h H hH hpos hd) (hp.1 _ hH)
    · rfl

end
end ConstrainedZeta.Hidden
