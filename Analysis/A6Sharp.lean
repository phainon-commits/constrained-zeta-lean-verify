import Analysis.A6Grid
import Analysis.A6Rate

/-! Fixed dimension sharpness, including the half-margin choice and zero variance. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Filter
noncomputable section

theorem grid_witness {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    CompactSpace (UnitCube d) ∧
    PackingBound (UnitCube d) ((2:ℝ)^d) d ∧
    (1:ℝ) ≤ ((d:NNReal):ℝ) ∧
    (∀ i : Nodes n d, LipschitzWith (d:NNReal) (gridHat i)) ∧
    (∀ (i : Nodes n d) x, gridHat i x ∈ Set.Icc (0:ℝ) 1) ∧
    0 < gridMargin n d ∧
    (∀ x, averageViolation (gridLaw n d) gridHat x = gridMargin n d) ∧
    (∀ π : Measure (Nodes n d), IsProbabilityMeasure π →
      ∃ x, averageViolation π gridHat x ≤ gridMargin n d) ∧
    variance (cubeLaw d) (averageViolation (gridLaw n d) gridHat) = 0 ∧
    (∀ τ : ℝ, 0 ≤ τ → τ < gridMargin n d → ∀ S : Finset (Nodes n d),
      (∀ x, ∃ i ∈ S, τ < gridHat i x) ↔ S.card = (n+1)^d) := by
  have hc : IsCompact (cube d) := by rw [cube, Set.pi_univ_Icc]; exact isCompact_Icc
  refine ⟨isCompact_iff_compactSpace.mp hc, by simpa using cube_packing d,
    ?_, gridHat_lip hn, ?_, by unfold gridMargin; positivity, gridHat_mean hn,
    fun π _ => gridHat_optimal hn π, gridHat_variance hn _, fun _ hτ ht => gridHat_exact hn hτ ht⟩
  · exact_mod_cast hd
  · intro i x
    have hb := gridHat_bound i x
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨hb.1,hb.2.trans ((div_le_one (by positivity : (0:ℝ) < n)).mpr h1)⟩

/-- Even at zero tolerance, no smaller exponent has a uniform constant. -/
theorem grid_obstruction {d : ℕ} (hd : 0 < d) {p C : ℝ}
    (hp : p < (d:ℝ)/(d+1)) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Nodes n d),
      (S.card:ℝ) ≤ C * (gridMargin n d)^(-p) →
        ∃ x, ∀ i ∈ S, gridHat i x = 0 := by
  filter_upwards [eventually_lt_grid_card hp hC, eventually_gt_atTop (0:ℕ)] with n h hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  intro S hS
  have hne : S.card ≠ (n+1)^d := by
    intro hcard
    rw [hcard] at hS
    push_cast at hS
    exact h.not_ge hS
  have hzero := mt (gridHat_exact hn (τ := 0) le_rfl (by positivity) S).mp hne
  push Not at hzero
  obtain ⟨x,hx⟩ := hzero
  exact ⟨x,fun i hi => le_antisymm (hx i hi) (gridHat_bound i x).1⟩

theorem grid_half {n d : ℕ} (hn : 0 < n) (S : Finset (Nodes n d)) :
    (∀ x, ∃ i ∈ S, gridMargin n d / 2 < gridHat i x) ↔ S.card = (n+1)^d := by
  have h : 0 < gridMargin n d := by unfold gridMargin; positivity
  exact gridHat_exact hn (by positivity) (half_lt_self h) S

end
end ConstrainedZeta.Hidden.Endpoint
