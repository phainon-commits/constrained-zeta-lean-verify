import Analysis.ContinuousHidden

open ConstrainedZeta.Hidden MeasureTheory Filter
open scoped Topology

private noncomputable def halfPass (_ : ℕ) (_ : Fin 1) : ℝ := 1/2

private theorem half_admissible : Admissible (slotMeasure 1) {0} halfPass :=
  ⟨fun _ _ => measurable_const, fun _ _ => Eventually.of_forall (by simp [halfPass]; norm_num)⟩

example : observable (slotMeasure 1) {0} halfPass [] = 1 := rfl

-- Repetition and the nontrivial factorial at order three.
example : observable (slotMeasure 1) {0} halfPass [0,0,0] = 1/8 := by
  rw [derivative_formula _ _ _ half_admissible _ (by simp)]
  norm_num [moment,halfPass]

example : mixed [0,0,0] (fun u => Real.log (Z (slotMeasure 1) {0} halfPass u)) 0 = 1/4 := by
  rw [mixed_logZ _ _ _ half_admissible _ (by decide) (by simp) _ (by simp [Inside])]
  have h : Nat.factorial 2 = 2 := rfl
  norm_num [zetaKernel,denom,halfPass,h]

-- Away from the origin the denominator matters.
example : mixed [0] (fun u => Real.log (Z (slotMeasure 1) {0} halfPass u)) (fun _ => 1/2) =
    2/3 := by
  rw [mixed_logZ _ _ _ half_admissible _ (by decide) (by simp) _ (by norm_num [Inside])]
  norm_num [zetaKernel,denom,halfPass]

example : ¬ Inside {0} (fun _ => 1) := by simp [Inside]

private def blocks : Fin 1 → Labels := fun _ => {0}

example : ∀ x ∈ cube 2, ∃ i ∈ ({0} : Labels), rho 1 / 2 ≤ viol (0 : Fin 2) blocks i x := by
  apply (viol_cover_iff _ _ _ Nat.zero_lt_one).mp
  intro j h
  have h0 : 0 ∈ blocks j := by simp [blocks]
  exact Finset.disjoint_left.mp h (by simp) h0

example : ¬ Excludes 2 (viol (0 : Fin 2) blocks) {1} := by
  rw [Excludes, ← viol_excludes_iff _ _ _ (by decide)]
  intro h
  exact h 0 (by simp [blocks])

-- The common zero set of a missed slot has positive measure in dimension three.
example : (∫ x, {x : Point 3 | ∀ i ∈ ({1} : Labels), viol (0 : Fin 3) blocks i x = 0}.indicator
    (fun _ => (1:ℝ)) x ∂uniformCube 3) = 1/8 := by
  rw [integral_viol_hard _ _ _ (by simp)]
  norm_num [blocks,rho]

example : (∫ x, {x : Point 3 | ∀ i ∈ ({0} : Labels), viol (0 : Fin 3) blocks i x = 0}.indicator
    (fun _ => (1:ℝ)) x ∂uniformCube 3) = 0 := by
  rw [integral_viol_hard _ _ _ (by simp)]
  simp [blocks]

example : Tendsto (fun t : ℝ => ∫ _x, Real.exp (-t * (1:ℝ)) ∂slotMeasure 1)
    atTop (𝓝 0) := by
  have h := tendsto_integral_exp_neg_residual (slotMeasure 1) (fun _ _ => (1:ℝ)) [0]
    (fun _ _ => measurable_const) (fun _ _ => Eventually.of_forall (fun _ => zero_le_one))
  rw [integral_zero_indicator_eq] at h
  simpa using h

-- Non-vacuity at b = k+1, and separation at the first unseen order.
example : ∃ (N : ℕ) (A B : Fin N → Labels),
    ContinuousPair (Finset.range 4) {0,1} 2 1 (0 : Fin 2) A B ∧
    observable (uniformCube 2) (Finset.range 4) (zeroWeight (residual (0 : Fin 2) A))
      ({0,1} : Labels).toList = 0 ∧
    0 < observable (uniformCube 2) (Finset.range 4) (zeroWeight (residual (0 : Fin 2) B))
      ({0,1} : Labels).toList := by
  obtain ⟨N,A,B,pair⟩ := b3_continuous (d := 2) (U := Finset.range 4) (R := {0,1})
    (b := 2) (k := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨N,A,B,pair,pair.separates (by decide) (by decide) (by decide)⟩
