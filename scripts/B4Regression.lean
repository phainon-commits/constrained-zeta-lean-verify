import Analysis.B4Optimal

open ConstrainedZeta.Hidden Finset Filter

-- Exercise parity cancellation with one base block and two prescribed labels.
example : ∃ A B : Fin (1 * 2^(range 2).card) → Labels,
    Trade (range 4) (range 2) 2 0 A B := by
  refine parity_trade (by decide) (by decide) (by decide) (by decide)
    (fun _ : Fin 1 => {2,3}) (fun _ => by decide) ?_
  intro S _ hs
  rw [card_eq_zero.mp (by omega : S.card = 0)]
  exact ⟨0,by simp⟩

example : ∃ H : Fin 40 → Labels, (∀ j, H j ∈ (range 8).powersetCard 4) ∧
    ∀ S ⊆ range 8, S.card ≤ 1 → ∃ j, Disjoint S (H j) := by
  apply many_misses (b := 4) (n := 1) (by decide) (by decide) (by decide)
  norm_num
  linarith [Real.add_one_le_exp 10]

-- A strict cover and a missed cell use the very same two-cell grid.
private def cells (j : Fin 2) : Labels := {j.val}
private theorem fits : 2 ≤ 2^1 := by decide

example : Excludes 1 (cubeViol fits cells) (range 2) := by
  apply (cubeViol_excludes_iff fits cells _ (by decide)).mp
  intro j h
  exact disjoint_left.mp h (mem_range.mpr j.isLt) (mem_singleton_self _)

example : ¬ Excludes 1 (cubeViol fits cells) {0} := by
  intro he
  exact (cubeViol_excludes_iff fits cells _ (by decide)).mpr he 1 (by decide)

example : ¬ Excludes 1 (cubeViol fits cells) ∅ := by
  intro he
  exact (cubeViol_excludes_iff fits cells _ (by decide)).mpr he 0 (by simp)

-- Instantiate the quantified statement on actual label sets, avoiding
-- an empty domain for the choice of a prescribed certificate.
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop,
    ∃ (q M s : ℕ) (hc : M ≤ q^2) (A B : Fin M → Labels),
      B4Witness (range (2*b)) (range 2) 1 2 s c C hc A B := by
  obtain ⟨c,C,hc,hC,hw⟩ := b4_optimal 1 (by decide : 0 < 2)
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1, hw] with b hb h
  exact h _ _ (card_range _) (mem_powersetCard.mpr ⟨range_mono (by omega),card_range _⟩)
