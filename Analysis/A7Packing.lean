import Analysis.EndpointLayer

/-! Volume II A §4. Lower ball masses give packing bounds; maximal packings give open nets. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
open scoped BigOperators

variable {X : Type*} [MetricSpace X]

/-- The packing bound at radii at most one used in the finiteization theorem. -/
def PackingBound (X : Type*) [MetricSpace X] (A d : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ T : Finset X,
    (T : Set X).Pairwise (fun x y => ρ ≤ dist x y) → (T.card : ℝ) ≤ A * ρ ^ (-d)

/-- A uniform lower bound on the mass of every open ball of radius at most one. -/
def BallMass [MeasurableSpace X] (μ : Measure X) (c d : ℝ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ d ≤ μ.real (Metric.ball x r)

theorem BallMass.packingConstant_one_le [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {c d : ℝ}
    (h : BallMass μ c d) (hc : 0 < c) (hd : 0 < d) : 1 ≤ (2 : ℝ) ^ d / c := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have hm : c ≤ μ.real (Metric.ball x 1) := by
    simpa only [Real.one_rpow, mul_one] using h x 1 zero_lt_one le_rfl
  exact (le_div_iff₀ hc).mpr (by
    rw [one_mul]
    exact hm.trans (measureReal_le_one.trans (Real.one_le_rpow (by norm_num) hd.le)))

/-- Disjoint open balls of half the separation radius consume disjoint probability mass. -/
theorem BallMass.packingBound [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {c d : ℝ}
    (h : BallMass μ c d) (hc : 0 < c) : PackingBound X ((2 : ℝ) ^ d / c) d := by
  intro ρ hρ hρ₁ T hsep
  have hr : 0 < ρ / 2 := half_pos hρ
  have hr₁ : ρ / 2 ≤ 1 := by linarith
  let balls := fun x : X => Metric.ball x (ρ / 2)
  have hdisj : (T : Set X).PairwiseDisjoint balls := by
    intro x hx y hy hne
    exact Metric.ball_disjoint_ball (by linarith [hsep hx hy hne])
  have hsum : (T.card : ℝ) * (c * (ρ / 2) ^ d) ≤ 1 := by
    calc
      _ = ∑ x ∈ T, c * (ρ / 2) ^ d := by simp
      _ ≤ ∑ x ∈ T, μ.real (balls x) := Finset.sum_le_sum (fun x _ => h x _ hr hr₁)
      _ = μ.real (⋃ x ∈ T, balls x) :=
        (measureReal_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)).symm
      _ ≤ 1 := measureReal_le_one
  calc
    (T.card : ℝ) ≤ 1 / (c * (ρ / 2) ^ d) :=
      (le_div_iff₀ (mul_pos hc (Real.rpow_pos_of_pos hr _))).mpr hsum
    _ = (2 : ℝ) ^ d / c * ρ ^ (-d) := by
      rw [Real.div_rpow hρ.le (by norm_num) d, Real.rpow_neg hρ.le d]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hρ d).ne',
        (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) d).ne']

/-- A packing bound gives a finite maximal separated set in any subset, with
strict open-ball coverage. No closedness or compactness of the subset is needed. -/
theorem PackingBound.exists_separated_open_net {A d ρ : ℝ} (h : PackingBound X A d)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (S : Set X) :
    ∃ T : Finset X, (T : Set X) ⊆ S ∧
      (T : Set X).Pairwise (fun x y => ρ ≤ dist x y) ∧
      (T.card : ℝ) ≤ A * ρ ^ (-d) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < ρ := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (A * ρ ^ (-d))
  let P := fun n : ℕ => ∃ T : Finset X, (T : Set X) ⊆ S ∧
    (T : Set X).Pairwise (fun x y => ρ ≤ dist x y) ∧ T.card = n
  have hP : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨T, hTS, hTsep, hTmax⟩ := Nat.findGreatest_spec (Nat.zero_le N) hP
  refine ⟨T, hTS, hTsep, h ρ hρ hρ₁ T hTsep, ?_⟩
  intro x hx
  by_contra hmiss
  have hxT : x ∉ T := fun hxT => hmiss ⟨x, hxT, by simpa using hρ⟩
  have hdist (y : X) (hy : y ∈ T) : ρ ≤ dist x y :=
    le_of_not_gt (fun hxy => hmiss ⟨y, hy, hxy⟩)
  have hS' : (↑(insert x T) : Set X) ⊆ S := by
    rw [Finset.coe_insert]
    exact Set.insert_subset_iff.mpr ⟨hx, hTS⟩
  have hsep' : (↑(insert x T) : Set X).Pairwise (fun u v => ρ ≤ dist u v) := by
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hTsep, fun y hy _ => ⟨hdist y hy, by rw [dist_comm]; exact hdist y hy⟩⟩
  have hcard' : (insert x T).card ≤ N := by
    exact_mod_cast ((h ρ hρ hρ₁ (insert x T) hsep').trans hN.le)
  have hmax := Nat.le_findGreatest hcard' (show P (insert x T).card from
    ⟨insert x T, hS', hsep', rfl⟩)
  rw [← hTmax, Finset.card_insert_of_notMem hxT] at hmax
  omega

end ConstrainedZeta.Hidden.Endpoint
