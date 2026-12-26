import Analysis.A7Equality
import Analysis.A7Trigger

/-! A concrete continuous model where the shifted variance test is stronger. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

def ramp (x : UnitCube 1) := 1/8 + 3/4 * x.val 0

theorem ramp_lip : LipschitzWith 1 ramp := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ht : dist (x.val 0) (y.val 0) ≤ dist x y := dist_le_pi_dist x.val y.val 0
  rw [ramp, ramp, dist_add_left, Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq,
    NNReal.coe_one, one_mul]
  exact le_trans (mul_le_of_le_one_left dist_nonneg (by norm_num)) ht

theorem ramp_unit (x : UnitCube 1) : ramp x ∈ Set.Icc (0:ℝ) 1 := by
  have h := cube_eval_mem_Icc x.property 0
  unfold ramp
  constructor <;> linarith [h.1,h.2]

private theorem unit_line (F : ℝ → ℝ) (hm : Measurable F) :
    (∫ x, F (x.val 0) ∂cubeLaw 1) = ∫ t in (0:ℝ)..1, F t := by
  have hs : MeasurableSet (cube 1) := by rw [cube, Set.pi_univ_Icc]; exact measurableSet_Icc
  have hi := cube_integral (d := 1) 0 F hm
  rw [uniformCube_eq_volume_restrict, ← integral_subtype_comap hs,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hi
  exact hi

theorem ramp_mean : (∫ x, ramp x ∂cubeLaw 1) = 1/2 := by
  unfold ramp
  rw [unit_line (fun t => 1/8 + 3/4 * t) (by fun_prop)]
  rw [intervalIntegral.integral_add (by exact intervalIntegrable_const)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul]
  norm_num [integral_id]

theorem ramp_var : variance (cubeLaw 1) ramp = 3/64 := by
  have hv : UnitLaw (cubeLaw 1) ramp :=
    ⟨ramp_lip.continuous.aestronglyMeasurable, Filter.Eventually.of_forall ramp_unit⟩
  have hi := hv.center (1/2)
  rw [ramp_mean, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at hi
  rw [← hi]
  have he (x : UnitCube 1) : (ramp x - 1/2)^2 = (9/16) * (x.val 0 - 1/2)^2 := by
    unfold ramp
    ring
  simp_rw [he]
  rw [integral_const_mul, unit_line (fun t => (t - 1/2)^2) (by fun_prop),
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^2) (1/2), integral_pow]
  norm_num

/-- At a = 0 the unshifted cubic test holds, but u = 2/3 rejects a zero. -/
theorem ramp_gap :
    BallMass (cubeLaw 1) 1 1 ∧ LipschitzWith 1 ramp ∧
    (∀ x, ramp x ∈ Set.Icc (0:ℝ) 1) ∧
    2 * (∫ x, ramp x ∂cubeLaw 1)^3 / (2*3) ≤ variance (cubeLaw 1) ramp ∧
    variance (cubeLaw 1) ramp + ((∫ x, ramp x ∂cubeLaw 1) - 2/3)^2 <
      2 * (2/3 : ℝ)^3 / (2*3) := by
  refine ⟨?_,ramp_lip,ramp_unit,?_⟩
  · intro x r hr hr1
    simpa using cube_ball x hr hr1
  · rw [ramp_var, ramp_mean]
    norm_num

end
end ConstrainedZeta.Hidden.Endpoint
