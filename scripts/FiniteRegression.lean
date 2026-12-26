import Analysis.A6Sharp
import Analysis.A7Strict

set_option autoImplicit false
open MeasureTheory Filter
open ConstrainedZeta.Hidden
open ConstrainedZeta.Hidden.Endpoint

example : ∀ x : UnitCube 1, ramp x ∈ Set.Icc (0:ℝ) 1 := ramp_unit
example : (∫ x, ramp x ∂cubeLaw 1) = 1/2 := ramp_mean
example : variance (cubeLaw 1) ramp = 3/64 := ramp_var
example : 2 * (1/2:ℝ)^3 / (2*3) ≤ variance (cubeLaw 1) ramp := by
  rw [ramp_var]
  norm_num
example : variance (cubeLaw 1) ramp + ((1/2:ℝ) - 2/3)^2 < 2 * (2/3:ℝ)^3/(2*3) := by
  rw [ramp_var]
  norm_num
example : BallMass (mix (cubeLaw 2) (corner 2) (1/3)) (1/3) 2 := by
  have h := A7_equality (d := 2) (L := 1) (a := 0) (u := 1) (c := 1/3)
    (by decide) (by norm_num) le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)
  simpa using h.2.1
example : (cubeLaw 0).real {y | dist y (origin 0) ≤ 0} = 1 := by
  simpa using origin_cdf (d := 0) (r := 0) le_rfl zero_le_one
example : (cubeLaw 1).real {y | dist y (origin 1) ≤ 0} = 0 := by
  simpa using origin_cdf (d := 1) (r := 0) le_rfl zero_le_one
example (x : UnitCube 3) : (1/8:ℝ) ≤ (cubeLaw 3).real (Metric.ball x (1/2)) := by
  convert cube_ball x (r := 1/2) (by norm_num) (by norm_num) using 1
  norm_num
example : ∃ j ∈ Finset.range 8, (j+1:ℝ)/(2*(1/(1/4))) ≤
    (Measure.dirac ()).real {_a : Unit | (1:ℝ)/2^(j+1) ≤ 1/4} := by
  exact dyadic_hit (Measure.dirac ()) (g := fun _ => 1/4) measurable_const
    zero_lt_one (by norm_num) (by intro; constructor <;> norm_num) (by simp) (by norm_num)
example : hat 4 1 (3/8) = 1/2 ∧ hat 4 2 (3/8) = 1/2 := by norm_num [hat]
example : gridMargin 2 2 = 1/18 := by norm_num [gridMargin]
example (S : Finset (Nodes 2 2)) :
    (∀ x, ∃ i ∈ S, 0 < gridHat i x) ↔ S.card = 9 :=
  gridHat_exact (by decide) le_rfl (by norm_num) S
example (S : Finset (Nodes 2 2)) :
    (∀ x, ∃ i ∈ S, gridMargin 2 2 / 2 < gridHat i x) ↔ S.card = 9 :=
  grid_half (by decide) S
example : variance (cubeLaw 2) (averageViolation (gridLaw 2 2) gridHat) = 0 :=
  gridHat_variance (by decide) _
example : ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Nodes n 2),
    (S.card:ℝ) ≤ 3*(gridMargin n 2)^(-(1/2:ℝ)) →
      ∃ x, ∀ i ∈ S, gridHat i x = 0 :=
  grid_obstruction (by decide) (by norm_num) (by norm_num)
