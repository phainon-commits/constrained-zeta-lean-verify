import Analysis.EndpointVolume
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset Polynomial
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {r : ℕ} {a : ℝ}

structure UnitLaw (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  meas : AEStronglyMeasurable f μ
  bounds : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1

def moment (μ : Measure Ω) (f : Ω → ℝ) (i : ℕ) := ∫ x, f x ^ i ∂μ

theorem UnitLaw.integrable_pow (h : UnitLaw μ f) (i : ℕ) :
    Integrable (fun x => f x ^ i) μ := by
  apply (integrable_const (1 : ℝ)).mono' (h.meas.pow i)
  filter_upwards [h.bounds] with x hx
  rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

theorem eval_range (P : ℝ[X]) (hp : P.natDegree ≤ r) (v : ℝ) :
    P.eval v = ∑ i ∈ range (r+1), P.coeff i * v ^ i := by
  have h := congrArg (eval v) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp))
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using h

theorem UnitLaw.integrable_eval (h : UnitLaw μ f) (P : ℝ[X]) :
    Integrable (fun x => P.eval (f x)) μ := by
  simp_rw [eval_range P (le_refl _)]
  exact integrable_finsetSum _ fun i _ => (h.integrable_pow i).const_mul _

theorem UnitLaw.integral_eval (h : UnitLaw μ f) (P : ℝ[X]) (hp : P.natDegree ≤ r) :
    (∫ x, P.eval (f x) ∂μ) = ∑ i ∈ range (r+1), P.coeff i * moment μ f i := by
  simp_rw [eval_range P hp]
  rw [integral_finsetSum _ (fun i _ => (h.integrable_pow i).const_mul _)]
  simp only [integral_const_mul, moment]

def denom (μ : Measure Ω) (f : Ω → ℝ) (P : ℝ[X]) := ∫ x, P.eval (f x) ^ 2 ∂μ
def numer (μ : Measure Ω) (f : Ω → ℝ) (P : ℝ[X]) := ∫ x, f x * P.eval (f x) ^ 2 ∂μ

def quotients (μ : Measure Ω) (f : Ω → ℝ) (r : ℕ) : Set ℝ :=
  {v | ∃ P : ℝ[X], P.natDegree ≤ r ∧ 0 < denom μ f P ∧ numer μ f P / denom μ f P = v}

def rayleigh (μ : Measure Ω) (f : Ω → ℝ) (r : ℕ) := sInf (quotients μ f r)

theorem UnitLaw.integrable_sq (h : UnitLaw μ f) (P : ℝ[X]) :
    Integrable (fun x => P.eval (f x) ^ 2) μ := by
  simp_rw [← Polynomial.eval_pow]
  exact h.integrable_eval _

theorem UnitLaw.integrable_num (h : UnitLaw μ f) (P : ℝ[X]) :
    Integrable (fun x => f x * P.eval (f x) ^ 2) μ := by
  have eqn (x : Ω) : f x * P.eval (f x)^2 = (X * P^2).eval (f x) := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
  simp_rw [eqn]
  exact h.integrable_eval _

theorem mean_mem (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (r : ℕ) :
    (∫ x, f x ∂μ) ∈ quotients μ f r := by
  refine ⟨1, by simp, ?_, ?_⟩ <;> simp [denom, numer]

omit [IsProbabilityMeasure μ] in
theorem UnitLaw.bdd (h : UnitLaw μ f) (r : ℕ) : BddBelow (quotients μ f r) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, -, hd, rfl⟩
  exact div_nonneg (integral_nonneg_of_ae
    (h.bounds.mono fun x hx => mul_nonneg hx.1 (sq_nonneg _))) hd.le

/-- The inequality is required also for null denominators. -/
theorem UnitLaw.le_rayleigh_iff (h : UnitLaw μ f) :
    a ≤ rayleigh μ f r ↔ ∀ P : ℝ[X], P.natDegree ≤ r → a * denom μ f P ≤ numer μ f P := by
  constructor
  · intro ha P hp
    by_cases hd : 0 < denom μ f P
    · exact (le_div_iff₀ hd).mp (ha.trans (csInf_le (h.bdd r) ⟨P, hp, hd, rfl⟩))
    have hz : denom μ f P = 0 := le_antisymm (not_lt.mp hd) (integral_nonneg fun _ => sq_nonneg _)
    rw [hz, mul_zero]
    exact integral_nonneg_of_ae (h.bounds.mono fun x hx => mul_nonneg hx.1 (sq_nonneg _))
  · intro hall
    apply le_csInf ⟨_, mean_mem μ f r⟩
    rintro _ ⟨P, hp, hd, rfl⟩
    exact (le_div_iff₀ hd).mpr (hall P hp)

theorem UnitLaw.lower (h : UnitLaw μ f) (ha : ∀ᵐ x ∂μ, a ≤ f x) (r : ℕ) :
    a ≤ rayleigh μ f r := by
  apply h.le_rayleigh_iff.mpr
  intro P _
  rw [denom, numer, ← integral_const_mul]
  exact integral_mono_ae ((h.integrable_sq P).const_mul _) (h.integrable_num P)
    (ha.mono fun x hx => mul_le_mul_of_nonneg_right hx (sq_nonneg _))

theorem UnitLaw.upper (h : UnitLaw μ f) (r : ℕ) : rayleigh μ f r ≤ 1 := by
  refine (csInf_le (h.bdd r) (mean_mem μ f r)).trans ?_
  have hi : Integrable f μ := by simpa using h.integrable_pow 1
  simpa using integral_mono_ae hi (integrable_const (1 : ℝ)) (h.bounds.mono fun _ hx => hx.2)

end
end ConstrainedZeta.Hidden.Endpoint
