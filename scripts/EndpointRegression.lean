import Analysis.AverageSupport
import Analysis.EndpointIntegral
import Analysis.EndpointAttainment

set_option autoImplicit false
open MeasureTheory
open ConstrainedZeta.Hidden
open ConstrainedZeta.Hidden.Endpoint

example : delta 0 0 0 ∈ gaps 0 0 0 := delta_mem_gaps _ _ _
example : delta 2 1 5 ≤ width 2 1 2 := delta_odd_le_width 2 1 2
example : kernel 0 1 1 = 1 ∧ kernel 0 1 2 = 0 := by norm_num [kernel]
example : weighted 0 2 (1/2) 1 (1/2) = 1/4 := by norm_num [weighted, kernel]
example : coef 3 2 = 48 ∧ coef 2 3 = 0 := by norm_num [coef, Nat.choose]
example : endpoint 3 (1/2) 1 1 = 0 := by norm_num [endpoint, cheb]
example : (∫ x in (0:ℝ)..1, (1-x)^2 * (1*x^0/1^1)) = 1/3 := by
  simpa using beta_monomial (d := 1) (L := 1) (δ := 1) (by decide) zero_lt_one zero_lt_one 2
example : J 1 1 (4/3) (2/3) = 1 := by
  norm_num [J, series, Finset.sum_range_succ, coef, Nat.choose]
example : ¬ (1 < J 1 1 (4/3) (2/3)) := by
  norm_num [J, series, Finset.sum_range_succ, coef, Nat.choose]
example : model 1 0 1 1 (3/4) 1 = 15/8 := by
  rw [← J_eq_model (by decide) (by decide) zero_lt_one (by norm_num) (by norm_num)]
  norm_num [J, series, Finset.sum_range_succ, coef, Nat.choose]
example {f : Point 1 → ℝ} (hf : Endpoint.Admissible 1 f)
    (hp : hankelPSD (uniformCube 1) f 0 (7/8)) : 0 < minimum f := by
  apply hf.positive_of_hankel (δ := 3/4) (r := 0) (a := 7/8)
  · norm_num
  · norm_num
  · norm_num
  · norm_num [J, series, Finset.sum_range_succ, coef, Nat.choose]
  · norm_num
  · exact hp
example : ¬ hankelPSD (uniformCube 1) (fun _ => 0) 0 1 := by
  intro hp
  have ht := hp (fun _ => 1)
  norm_num [Endpoint.moment] at ht
example : denom (uniformCube 1) (fun _ => 0) Polynomial.X = 0 := by simp [Endpoint.denom]
example : averagedJet (uniformCube 1) (uniformCube 1) (fun _ _ => 1) 0 = 1 := by
  rw [averagedJet_eq _ _ _ measurable_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)]
  simp

example : ∀ x : Unit, 2 * (1 - Real.exp ((-1 : ℝ) * unitResidual (fun _ => 1) x)) = 1 :=
  (unitResidual_spec continuous_const (fun _ => ⟨zero_le_one, le_rfl⟩)).2.2
