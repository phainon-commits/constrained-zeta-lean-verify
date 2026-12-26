import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Evaluation of the endpoint model integral against a power-law density. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory
open scoped Interval

private theorem beta_unscaled {d : ℕ} (hd : 0 < d) (δ : ℝ) (j : ℕ) :
    (∫ x in (0 : ℝ)..δ, (δ - x) ^ j * ((d : ℝ) * x ^ (d - 1))) =
      δ ^ d * δ ^ j / ((d + j).choose j : ℝ) := by
  induction j generalizing d with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.add_zero, Nat.choose_zero_right,
      Nat.cast_one, div_one]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hd]
    simp only [zero_pow hd.ne', sub_zero]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
    rw [hcast]
    field_simp [hd'.ne']
  | succ j ih =>
    have hu (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) δ) :
        HasDerivAt (fun y => (δ - y) ^ (j + 1)) (-(j + 1 : ℝ) * (δ - x) ^ j) x := by
      have hsub : HasDerivAt (fun y : ℝ => δ - y) (-1) x := by
        simpa using (hasDerivAt_const x δ).fun_sub (hasDerivAt_id' x)
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_neg, mul_one, neg_mul]
        using hsub.fun_pow (j + 1)
    have hv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) δ) :
        HasDerivAt (fun y : ℝ => y ^ d) ((d : ℝ) * x ^ (d - 1)) x := hasDerivAt_pow d x
    have hiu : IntervalIntegrable (fun x : ℝ => -(j + 1 : ℝ) * (δ - x) ^ j) volume 0 δ := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hiv : IntervalIntegrable (fun x : ℝ => (d : ℝ) * x ^ (d - 1)) volume 0 δ := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv
    simp only [sub_self, zero_pow (Nat.succ_ne_zero j), zero_mul, zero_pow hd.ne',
      mul_zero, sub_zero, zero_sub] at hparts
    have hd' : (0 : ℝ) < d + 1 := by positivity
    have hscale : (fun x : ℝ => -(j + 1 : ℝ) * (δ - x) ^ j * x ^ d) =
        fun x => (-((j + 1 : ℝ) / (d + 1))) * ((δ - x) ^ j * ((d + 1 : ℝ) * x ^ d)) := by
      funext x
      field_simp [hd'.ne']
    rw [hparts, hscale, intervalIntegral.integral_const_mul, neg_mul, neg_neg]
    have hidx : d + 1 + j = d + (j + 1) := by omega
    have hIH : (∫ x in (0 : ℝ)..δ, (δ - x) ^ j * ((d + 1 : ℝ) * x ^ d)) =
        δ ^ (d + 1) * δ ^ j / ((d + (j + 1)).choose j : ℝ) := by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hidx] using
        ih (d := d + 1) (Nat.succ_pos d)
    rw [hIH]
    have hcn : (d + (j + 1)).choose (j + 1) * (j + 1) =
        (d + (j + 1)).choose j * (d + 1) := by
      have hsub : d + (j + 1) - j = d + 1 := by omega
      simpa only [hsub] using Nat.choose_succ_right_eq (d + (j + 1)) j
    have hc : ((d + (j + 1)).choose (j + 1) : ℝ) * (j + 1) =
        ((d + (j + 1)).choose j : ℝ) * (d + 1) := by exact_mod_cast hcn
    have hc₁ : 0 < ((d + (j + 1)).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ d + (j + 1))
    have hc₂ : 0 < ((d + (j + 1)).choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left (j + 1) d)
    have hratio : (j + 1 : ℝ) / (d + 1) / ((d + (j + 1)).choose j : ℝ) =
        1 / ((d + (j + 1)).choose (j + 1) : ℝ) := by
      field_simp [hd'.ne', hc₁.ne', hc₂.ne']
      linear_combination hc
    calc
      _ = δ ^ d * δ ^ (j + 1) * ((j + 1 : ℝ) / (d + 1) /
          ((d + (j + 1)).choose j : ℝ)) := by rw [pow_succ δ d, pow_succ δ j]; ring
      _ = _ := by rw [hratio, one_div, div_eq_mul_inv]

/-- The integral of each endpoint monomial against `d (x/L)^d`. -/
theorem beta_monomial {d : ℕ} (hd : 0 < d) {L δ : ℝ} (hL : 0 < L) (_hδ : 0 < δ) (j : ℕ) :
    (∫ x in (0 : ℝ)..δ, (δ - x) ^ j * ((d : ℝ) * x ^ (d - 1) / L ^ d)) =
      (δ / L) ^ d * δ ^ j / ((d + j).choose j : ℝ) := by
  have hscale : (fun x : ℝ => (δ - x) ^ j * ((d : ℝ) * x ^ (d - 1) / L ^ d)) =
      fun x => (L ^ d)⁻¹ * ((δ - x) ^ j * ((d : ℝ) * x ^ (d - 1))) := by
    funext x
    ring
  rw [hscale, intervalIntegral.integral_const_mul, beta_unscaled hd δ j, div_pow]
  field_simp [hL.ne']

end ConstrainedZeta.Hidden.Endpoint
