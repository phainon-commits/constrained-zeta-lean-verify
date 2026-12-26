import Analysis.EndpointLayer
import Analysis.EndpointBeta

/-! Volume II A §2.1. The lower endpoint integral with a cutoff power. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

noncomputable section

open MeasureTheory
open scoped Interval

/-- The density of the power-law endpoint model. -/
def density (d : ℕ) (L x : ℝ) : ℝ :=
  (d : ℝ) * x ^ (d - 1) / L ^ d

/-- The endpoint kernel multiplied by the cutoff factor. -/
def weighted (j s : ℕ) (δ B x : ℝ) : ℝ :=
  kernel j δ x * (1 - x / B) ^ s

theorem intervalIntegrable_weighted_density (d j s : ℕ) (L δ B : ℝ) :
    IntervalIntegrable
      (fun x => (δ - x) ^ j * (1 - x / B) ^ s * density d L x) volume 0 δ := by
  apply Continuous.intervalIntegrable
  unfold density
  fun_prop

private theorem weighted_succ (j s : ℕ) (δ B x : ℝ) :
    weighted j (s + 1) δ B x =
      (1 - δ / B) * weighted j s δ B x + B⁻¹ * weighted (j + 1) s δ B x := by
  by_cases hx : x ≤ δ
  · simp only [weighted, kernel, if_pos hx, pow_succ, div_eq_mul_inv]
    ring
  · simp only [weighted, kernel, if_neg hx, zero_mul, add_zero, mul_zero]

private theorem weighted_density_succ (d j s : ℕ) (L δ B x : ℝ) :
    (δ - x) ^ j * (1 - x / B) ^ (s + 1) * density d L x =
      (1 - δ / B) * ((δ - x) ^ j * (1 - x / B) ^ s * density d L x) +
        B⁻¹ * ((δ - x) ^ (j + 1) * (1 - x / B) ^ s * density d L x) := by
  simp only [pow_succ, div_eq_mul_inv]
  ring

/-- A power-law lower tail controls the endpoint integral with any natural cutoff power. -/
theorem weighted_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {d : ℕ} {L δ B : ℝ} (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < B)
    (hvol : ∀ t : ℝ, 0 ≤ t → t ≤ δ → (t / L) ^ d ≤ μ.real {x | f x ≤ t})
    (j s : ℕ) :
    Integrable (fun x => weighted j s δ B (f x)) μ ∧
      (∫ x in (0 : ℝ)..δ, (δ - x) ^ j * (1 - x / B) ^ s * density d L x) ≤
        ∫ x, weighted j s δ B (f x) ∂μ := by
  induction s generalizing j with
  | zero =>
      simp only [weighted, pow_zero, mul_one, density]
      rw [beta_monomial hd hL hδ j]
      exact ⟨integrable_kernel μ hm hn hδ.le j, kernel_bound μ hm hn hL hδ.le hvol j⟩
  | succ s ih =>
      have hBpos := hδ.trans hB
      have hscale : 0 ≤ 1 - δ / B := sub_nonneg.mpr ((div_le_one hBpos).mpr hB.le)
      have hinv : 0 ≤ B⁻¹ := inv_nonneg.mpr hBpos.le
      obtain ⟨hint, hle⟩ := ih j
      obtain ⟨hint', hle'⟩ := ih (j + 1)
      have hi := hint.const_mul (1 - δ / B)
      have hi' := hint'.const_mul B⁻¹
      simp_rw [weighted_succ, weighted_density_succ]
      refine ⟨hi.add hi', ?_⟩
      rw [integral_add hi hi', integral_const_mul, integral_const_mul,
        intervalIntegral.integral_add
          ((intervalIntegrable_weighted_density d j s L δ B).const_mul (1 - δ / B))
          ((intervalIntegrable_weighted_density d (j + 1) s L δ B).const_mul B⁻¹),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hle hscale) (mul_le_mul_of_nonneg_left hle' hinv)

end

end ConstrainedZeta.Hidden.Endpoint
