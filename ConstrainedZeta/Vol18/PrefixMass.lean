import Std

namespace PrefixMass

theorem finite_minimum (F : Nat → Rat) (last : Nat) :
    ∃ j, j ≤ last ∧ ∀ i, i ≤ last → F j ≤ F i := by
  induction last with
  | zero =>
    exact ⟨0, Nat.le_refl 0, fun i hi => by simp [Nat.eq_zero_of_le_zero hi]⟩
  | succ last ih =>
    obtain ⟨j, hj, hmin⟩ := ih
    by_cases hnew : F (last + 1) ≤ F j
    · refine ⟨last + 1, Nat.le_refl _, ?_⟩
      intro i hi
      by_cases heq : i = last + 1
      · simp [heq]
      · have hprev : i ≤ last := by omega
        have := hmin i hprev
        grind
    · refine ⟨j, by omega, ?_⟩
      intro i hi
      by_cases heq : i = last + 1
      · subst i
        grind
      · exact hmin i (by omega)

theorem prefix_at_minimum (M : Nat → Rat) (k : Rat) (i j : Nat)
    (hmin : M j - k * (j : Rat) ≤ M i - k * (i : Rat)) :
    M j - M i ≤ k * ((j : Rat) - (i : Rat)) := by
  grind

theorem next_block_at_minimum (M : Nat → Rat) (k : Rat) (j width : Nat)
    (hmin : M j - k * (j : Rat) ≤ M (j + width) - k * ((j + width : Nat) : Rat)) :
    k * (width : Rat) ≤ M (j + width) - M j := by
  have hcast : ((j + width : Nat) : Rat) = (j : Rat) + (width : Rat) := by simp
  rw [hcast] at hmin
  grind

theorem blocks_at_a_minimum (M : Nat → Rat) (k : Rat) (last width : Nat)
    (hmono : ∀ i j, i ≤ j → M i ≤ M j)
    (hterminal : k * (width : Rat) ≤ M (last + 1) - M last) :
    ∃ j, j ≤ last ∧
      (∀ i, i ≤ j → M j - M i ≤ k * ((j : Rat) - (i : Rat))) ∧
      k * (width : Rat) ≤ M (j + width) - M j := by
  obtain ⟨j, hj, hmin⟩ := finite_minimum (fun i => M i - k * (i : Rat)) last
  refine ⟨j, hj, fun i hi => prefix_at_minimum M k i j (hmin i (by omega)), ?_⟩
  by_cases hinside : j + width ≤ last
  · exact next_block_at_minimum M k j width (hmin (j + width) hinside)
  · have hleft := hmono j last hj
    have hright := hmono (last + 1) (j + width) (by omega)
    grind

#print axioms finite_minimum
#print axioms prefix_at_minimum
#print axioms next_block_at_minimum
#print axioms blocks_at_a_minimum

end PrefixMass
