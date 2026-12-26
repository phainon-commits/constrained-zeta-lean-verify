import Analysis.EndpointCube
import Analysis.EndpointFactor

/-! Volume II A, equation (1), including a shift by any real constant. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Polynomial
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {v δ B : ℝ} {m s : ℕ}

theorem UnitLaw.integrable_cutoff (h : UnitLaw μ f) (v B : ℝ) (n : ℕ) :
    Integrable (fun x => (1 - (f x - v) / B)^n) μ := by
  have he (x : Ω) : (1 - (f x - v) / B) ^ n =
      ((1 - (X - C v) * C B⁻¹)^n).eval (f x) := by
    rw [Polynomial.eval_pow, eval_sub, eval_one, eval_mul, eval_sub, eval_X, eval_C, eval_C,
      div_eq_mul_inv]
  simp_rw [he]
  exact h.integrable_eval _

theorem UnitLaw.endpoint_test (h : UnitLaw μ f) (hδ : 0 < δ) (hB : δ < B)
    (hr : v + δ ≤ rayleigh μ f (m+s)) :
    (∫ x, endpoint (2*m+1) δ B (f x - v) * (1 - (f x - v) / B)^(2*s) ∂μ) ≤
    ∫ x, (1 - (f x - v) / B)^(2*s) ∂μ := by
  obtain ⟨Q,hdeg,he⟩ := endpoint_factorization m s hδ hB
  let P := Q.comp (X - C v)
  have hd : P.natDegree ≤ m+s := by
    have hd1 : (X - C v).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hdeg hd1).trans (Nat.mul_one _).le)
  have hp (x : Ω) : P.eval (f x) = Q.eval (f x - v) := by
    unfold P
    rw [eval_comp, eval_sub, eval_X, eval_C]
  have hw := h.le_rayleigh_iff.mp hr P hd
  have hpoint (x : Ω) :
      endpoint (2*m+1) δ B (f x - v) * (1 - (f x - v) / B)^(2*s) =
      (1 - (f x - v) / B)^(2*s) -
        (f x * P.eval (f x)^2 - (v+δ) * P.eval (f x)^2) := by
    rw [hp]
    linear_combination -(he (f x - v))
  have hi : Integrable (fun x => f x * P.eval (f x)^2 - (v+δ) * P.eval (f x)^2) μ :=
    (h.integrable_num P).sub ((h.integrable_sq P).const_mul (v+δ))
  simp_rw [hpoint]
  rw [integral_sub (h.integrable_cutoff _ _ _) hi,
    integral_sub (h.integrable_num P) ((h.integrable_sq P).const_mul _), integral_const_mul]
  exact sub_le_self _ (sub_nonneg.mpr hw)

theorem UnitLaw.endpoint_mean_le (h : UnitLaw μ f) (hδ : 0 < δ) (hB : δ < B)
    (hr : v + δ ≤ rayleigh μ f m) :
    (∫ x, endpoint (2*m+1) δ B (f x - v) ∂μ) ≤ 1 := by
  simpa using h.endpoint_test (m := m) (s := 0) hδ hB hr

end
end ConstrainedZeta.Hidden.Endpoint
