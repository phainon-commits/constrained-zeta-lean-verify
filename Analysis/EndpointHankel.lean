import Analysis.EndpointRayleigh
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Volume II A §3. The finite Hankel criterion and dependence on moments. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

noncomputable section

open MeasureTheory Finset Polynomial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {r : ℕ} {a : ℝ}

/-- The quadratic form of the shifted Hankel matrix is nonnegative. -/
def hankelPSD (μ : Measure Ω) (f : Ω → ℝ) (r : ℕ) (a : ℝ) : Prop :=
  ∀ c : ℕ → ℝ,
    0 ≤ ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
      c i * c j * (moment μ f (i + j + 1) - a * moment μ f (i + j))

private theorem hankel_form (h : UnitLaw μ f) (P : ℝ[X]) (c : ℕ → ℝ)
    (heval : ∀ v : ℝ, P.eval v = ∑ i ∈ range (r + 1), c i * v ^ i) :
    numer μ f P - a * denom μ f P =
      ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
        c i * c j * (moment μ f (i + j + 1) - a * moment μ f (i + j)) := by
  have hpoint (v : ℝ) :
      (v - a) * P.eval v ^ 2 =
        ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
          c i * c j * (v ^ (i + j + 1) - a * v ^ (i + j)) := by
    rw [heval, pow_two, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [pow_add, pow_one]
    ring
  have hterm (i j : ℕ) :
      Integrable (fun x => c i * c j * (f x ^ (i + j + 1) - a * f x ^ (i + j))) μ :=
    ((h.integrable_pow _).sub ((h.integrable_pow _).const_mul a)).const_mul _
  unfold numer denom
  rw [← integral_const_mul, ← integral_sub (h.integrable_num P) ((h.integrable_sq P).const_mul a)]
  simp_rw [← sub_mul, hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hterm i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hterm i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_sub (h.integrable_pow _) ((h.integrable_pow _).const_mul a),
    integral_const_mul]
  rfl

/-- A4's finite test for a lower bound on the Rayleigh value. -/
theorem hankelPSD_iff_le_rayleigh (h : UnitLaw μ f) :
    hankelPSD μ f r a ↔ a ≤ rayleigh μ f r := by
  rw [h.le_rayleigh_iff]
  constructor
  · intro hpsd P hp
    exact sub_nonneg.mp ((hankel_form h P P.coeff (eval_range P hp)).symm ▸ hpsd P.coeff)
  · intro hq c
    let P : ℝ[X] := ∑ i ∈ range (r + 1), C (c i) * X ^ i
    have hp : P.natDegree ≤ r := by
      apply natDegree_sum_le_of_forall_le
      exact fun i hi => (natDegree_C_mul_X_pow_le (c i) i).trans
        (Nat.le_of_lt_succ (mem_range.mp hi))
    have heval (v : ℝ) : P.eval v = ∑ i ∈ range (r + 1), c i * v ^ i := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact hankel_form h P c heval ▸ sub_nonneg.mpr (hq P hp)

/-- The Rayleigh value depends only on moments through order 2r + 1. -/
theorem rayleigh_congr (hf : UnitLaw μ f) (hg : UnitLaw μ g)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * r + 1 → moment μ f j = moment μ g j) :
    rayleigh μ f r = rayleigh μ g r := by
  have hm0 (j : ℕ) (hj : j ≤ 2 * r + 1) : moment μ f j = moment μ g j := by
    cases j with
    | zero => simp [moment]
    | succ j => exact hm _ (Nat.succ_pos _) hj
  have hpsd (b : ℝ) : hankelPSD μ f r b ↔ hankelPSD μ g r b := by
    have hform (c : ℕ → ℝ) :
        (∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
          c i * c j * (moment μ f (i + j + 1) - b * moment μ f (i + j))) =
        ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
          c i * c j * (moment μ g (i + j + 1) - b * moment μ g (i + j)) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      rw [hm0 (i + j + 1) (by omega), hm0 (i + j) (by omega)]
    unfold hankelPSD
    simp only [hform]
  have hcompare (b : ℝ) : b ≤ rayleigh μ f r ↔ b ≤ rayleigh μ g r := by
    rw [← hankelPSD_iff_le_rayleigh hf, ← hankelPSD_iff_le_rayleigh hg]
    exact hpsd b
  exact le_antisymm ((hcompare _).mp le_rfl) ((hcompare _).mpr le_rfl)

end

end ConstrainedZeta.Hidden.Endpoint
