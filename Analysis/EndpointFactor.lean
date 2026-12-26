import Analysis.EndpointCheb
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-! Volume II A §2.1. The odd endpoint weight and an explicit polynomial square factor. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open Polynomial
noncomputable section

private theorem cheb_mul_two (x : ℝ) : ∀ b a : ℕ, b ≤ a →
    2 * cheb a x * cheb b x = cheb (a + b) x + cheb (a - b) x := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hba
    match b with
    | 0 => simp only [cheb_zero, Nat.add_zero, Nat.sub_zero]; ring
    | 1 =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [cheb_one, show k + 1 - 1 = k by omega, cheb_add_two k]
      ring
    | b + 2 =>
      have h₁ := ih (b + 1) (by omega) a (by omega)
      have h₀ := ih b (by omega) a (by omega)
      have hplus : cheb (a + (b + 2)) x =
          2 * x * cheb (a + (b + 1)) x - cheb (a + b) x := by
        rw [show a + (b + 2) = (a + b) + 2 by omega,
          show a + (b + 1) = (a + b) + 1 by omega, cheb_add_two]
      have hminus : cheb (a - b) x =
          2 * x * cheb (a - (b + 1)) x - cheb (a - (b + 2)) x := by
        rw [show a - b = (a - (b + 2)) + 2 by omega,
          show a - (b + 1) = (a - (b + 2)) + 1 by omega, cheb_add_two]
      rw [cheb_add_two b, hplus]
      linear_combination 2 * x * h₁ - h₀ - hminus

/-- The partial sum starting with 1 and adding twice each Chebyshev term. -/
def chebPartialSum : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, x => chebPartialSum k x + 2 * cheb (k + 1) x

private theorem one_sub_mul_chebPartialSum (k : ℕ) (x : ℝ) :
    (1 - x) * chebPartialSum k x = cheb k x - cheb (k + 1) x := by
  induction k with
  | zero => simp [chebPartialSum]
  | succ k ih =>
    simp only [chebPartialSum, cheb_add_two]
    linear_combination ih

theorem chebyshev_odd_endpoint_factorization (k : ℕ) (x : ℝ) :
    1 - cheb (2 * k + 1) x = (1 - x) * chebPartialSum k x ^ 2 := by
  induction k with
  | zero => simp [chebPartialSum]
  | succ k ih =>
    have hprod₀ : 2 * cheb (k + 1) x * cheb k x = cheb (2 * k + 1) x + x := by
      simpa only [show k + 1 + k = 2 * k + 1 by omega,
        show k + 1 - k = 1 by omega, cheb_one] using cheb_mul_two x k (k + 1) (by omega)
    have hprod₁ : 2 * cheb (k + 2) x * cheb (k + 1) x = cheb (2 * k + 3) x + x := by
      simpa only [show k + 2 + (k + 1) = 2 * k + 3 by omega,
        show k + 2 - (k + 1) = 1 by omega, cheb_one] using
        cheb_mul_two x (k + 1) (k + 2) (by omega)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    simp only [chebPartialSum]
    linear_combination ih - 4 * cheb (k + 1) x * one_sub_mul_chebPartialSum k x -
      hprod₀ + hprod₁ - 2 * cheb (k + 1) x * cheb_add_two k x

/-- Apply the Chebyshev recurrence to a polynomial argument. -/
private def chebPoly : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, _ => 1
  | 1, p => p
  | k + 2, p => C 2 * p * chebPoly (k + 1) p - chebPoly k p

private theorem eval_chebPoly (n : ℕ) (p : Polynomial ℝ) (x : ℝ) :
    (chebPoly n p).eval x = cheb n (p.eval x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebPoly]
  | one => simp [chebPoly]
  | more n h₀ h₁ => simp only [chebPoly, cheb_add_two, eval_sub, eval_mul, eval_C, h₀, h₁]

private theorem natDegree_chebPoly (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) :
    (chebPoly n p).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebPoly]
  | one => exact hp
  | more n h₀ h₁ =>
    simp only [chebPoly]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have hm : (C 2 * p).natDegree ≤ 1 := (natDegree_C_mul_le 2 p).trans hp
      simpa only [Nat.add_comm 1 (n + 1)] using natDegree_mul_le_of_le hm h₁
    · exact h₀.trans (by omega)

private def partialSumPoly (p : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => partialSumPoly p k + C 2 * chebPoly (k + 1) p

private theorem eval_partialSumPoly (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    (partialSumPoly p k).eval x = chebPartialSum k (p.eval x) := by
  induction k with
  | zero => simp [partialSumPoly, chebPartialSum]
  | succ k ih =>
    simp only [partialSumPoly, chebPartialSum, eval_add, eval_mul, eval_C, ih, eval_chebPoly]

private theorem natDegree_partialSumPoly (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) (k : ℕ) :
    (partialSumPoly p k).natDegree ≤ k := by
  induction k with
  | zero => simp [partialSumPoly]
  | succ k ih =>
    simp only [partialSumPoly]
    exact natDegree_add_le_of_degree_le (ih.trans (Nat.le_succ k))
      ((natDegree_C_mul_le 2 _).trans (natDegree_chebPoly (k + 1) p hp))

private def shiftPoly (δ B : ℝ) : Polynomial ℝ :=
  (C (B + δ) - C 2 * X) * C (B - δ)⁻¹

private theorem eval_shiftPoly (δ B x : ℝ) :
    (shiftPoly δ B).eval x = (B + δ - 2 * x) / (B - δ) := by
  simp [shiftPoly, div_eq_mul_inv]

private theorem natDegree_shiftPoly (δ B : ℝ) : (shiftPoly δ B).natDegree ≤ 1 := by
  apply (natDegree_mul_C_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · exact (natDegree_C_mul_le 2 X).trans natDegree_X_le

/-- The shifted endpoint weight as a real polynomial. -/
def endpointPolynomial (n : ℕ) (δ B : ℝ) : Polynomial ℝ :=
  C (1 / 2) * (1 + chebPoly n (shiftPoly δ B))

theorem eval_endpointPolynomial (n : ℕ) (δ B x : ℝ) :
    (endpointPolynomial n δ B).eval x = endpoint n δ B x := by
  simp only [endpointPolynomial, eval_mul, eval_C, eval_add, eval_one, eval_chebPoly,
    eval_shiftPoly, endpoint]
  ring

theorem natDegree_endpointPolynomial (n : ℕ) (δ B : ℝ) :
    (endpointPolynomial n δ B).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans
    (natDegree_add_le_of_degree_le (by simp) (natDegree_chebPoly n _ (natDegree_shiftPoly δ B)))

/-- For odd Chebyshev degree and even cutoff exponent, the endpoint residual is
a polynomial square times the offset from the endpoint. -/
theorem endpoint_factorization (m s : ℕ) {δ B : ℝ} (_hδ : 0 < δ) (hδB : δ < B) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ m + s ∧ ∀ x : ℝ,
      (1 - endpoint (2 * m + 1) δ B x) * (1 - x / B) ^ (2 * s) =
        (x - δ) * Q.eval x ^ 2 := by
  let L : Polynomial ℝ := 1 - X * C B⁻¹
  let S := partialSumPoly (shiftPoly δ B) m
  refine ⟨C (Real.sqrt ((B - δ)⁻¹)) * (S * L ^ s), ?_, ?_⟩
  · have hL : L.natDegree ≤ 1 := by
      unfold L
      exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_C_le _ _).trans natDegree_X_le))
    have hs : (L ^ s).natDegree ≤ s := by simpa using natDegree_pow_le_of_le s hL
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le_of_le (natDegree_partialSumPoly _ (natDegree_shiftPoly δ B) m) hs)
  · intro x
    have hdiff : B - δ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hδB)
    let v := (B + δ - 2 * x) / (B - δ)
    have hv : 1 - v = 2 * (x - δ) / (B - δ) := by
      dsimp [v]
      (field_simp; ring)
    have hsqrt : Real.sqrt ((B - δ)⁻¹) ^ 2 = (B - δ)⁻¹ :=
      Real.sq_sqrt (inv_nonneg.mpr (sub_nonneg.mpr hδB.le))
    have hL : L.eval x = 1 - x / B := by
      simp only [L, eval_sub, eval_one, eval_mul, eval_X, eval_C, div_eq_mul_inv]
    have hS : S.eval x = chebPartialSum m v := by
      simp only [S, eval_partialSumPoly, eval_shiftPoly, v]
    have hhalf : 1 - endpoint (2 * m + 1) δ B x = (1 - cheb (2 * m + 1) v) / 2 := by
      unfold endpoint v
      ring
    rw [hhalf, chebyshev_odd_endpoint_factorization, hv]
    rw [eval_mul, eval_C, eval_mul, eval_pow, hS, hL, mul_pow, hsqrt]
    rw [pow_mul' (1 - x / B) 2 s, mul_pow]
    ring

end
end ConstrainedZeta.Hidden.Endpoint



