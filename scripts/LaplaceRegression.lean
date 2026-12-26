import Analysis.EndpointLaplace

set_option autoImplicit false
open ConstrainedZeta.Hidden.Endpoint MeasureTheory Real Filter Topology

example : phase 0 = 0 := by simp [phase]
example : endpoint 0 (1/2) 1 0 = 1 := by norm_num [endpoint]
example : endpoint 1 (1/4) 1 0 = 4/3 := by norm_num [endpoint]
example : endpoint 1 (1/4) 1 1 = 0 := by norm_num [endpoint]
example : endpoint 2 (1/4) 1 1 = 1 := by norm_num [endpoint, cheb_add_two]
example : 1 - 1/2 - (1:ℝ)^2/2 ≤ √(1-1:ℝ) := sqrt_quadratic_lower zero_le_one le_rfl
example : ¬ ((1:ℝ)-1/2 ≤ √(1-1:ℝ)) := by norm_num
example : Tendsto (fun u : ℝ => u^3 * expMoment 2 u) atTop (𝓝 2) := by
  simpa using tendsto_expMoment 2
example : Tendsto (fun u : ℝ => u^2 * (expMoment 1 u - u * expMoment 3 u))
    atTop (𝓝 1) := by simpa using tendsto_expMoment_corrected 1
example : Tendsto (fun i : ℕ => model i 0 1 2 ((log i/i)^2) 1 /
    (((1:ℕ).factorial:ℝ)/(4*2^1) * (√(1*(log i/i)^2)/i)^1 * exp (2*log i/√1)))
    atTop (𝓝 1) := by
  apply endpoint_asymptotic (B := fun _ => 1) (L := fun _ => 2) (s := fun _ => 0)
    (n := id) (v := fun i => log i) (b := 1) (M := 1) (c := 1) (D := 1) (C := 0)
    (by decide) zero_lt_one zero_lt_one
  · exact Eventually.of_forall fun i => by simp
  · exact Eventually.of_forall fun i => by norm_num
  · exact Eventually.of_forall fun i => by simp
