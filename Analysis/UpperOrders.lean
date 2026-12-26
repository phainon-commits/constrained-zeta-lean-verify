import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Volume II A §2.2. A logarithmic cutoff that keeps the order perturbation
within the range of the endpoint asymptotic, while giving a uniform 1/k tail. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

/-- Half the even cutoff exponent. -/
def cut (k : ℕ) : ℕ := ⌈(log (k:ℝ))^3⌉₊

/-- Width used in the upper-tail estimate. -/
def edge (k : ℕ) : ℝ := 1 / (log (k:ℝ))^2

/-- Remaining degree for the Chebyshev polynomial. -/
def lead (k : ℕ) : ℕ := k - 2 * cut k

private theorem log_nat_top :
    Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem edge_limit : Tendsto edge atTop (𝓝 0) := by
  unfold edge
  simpa only [Pi.inv_apply, one_div, inv_pow, zero_pow, OfNat.ofNat_ne_zero,
    not_false_eq_true, ne_eq] using log_nat_top.inv_tendsto_atTop.pow 2

theorem log_edge_limit :
    Tendsto (fun k : ℕ => log (k:ℝ) * edge k) atTop (𝓝 0) := by
  apply log_nat_top.inv_tendsto_atTop.congr'
  filter_upwards [log_nat_top.eventually_gt_atTop 0] with k hk
  rw [Pi.inv_apply, edge]
  field_simp

theorem edge_bounds : ∀ᶠ k in atTop, 0 ≤ edge k ∧ edge k ≤ 1/2 := by
  filter_upwards [edge_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k hk
  exact ⟨by unfold edge; positivity, hk.le⟩

theorem cut_sqrt : ∀ᶠ k in atTop, ((2 * cut k : ℕ) : ℝ) ≤ √(k:ℝ) := by
  have small := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).bound (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually small,
    log_nat_top.eventually_ge_atTop 1] with k hk hl
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  have h₁ : 1 ≤ (log (k:ℝ))^3 := one_le_pow₀ hl
  have h₂ : (cut k:ℝ) < (log (k:ℝ))^3 + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [abs_of_nonneg (zero_le_one.trans h₁)] at hk
  push_cast
  linarith

theorem cut_le : ∀ᶠ k in atTop, 2 * cut k ≤ k := by
  filter_upwards [cut_sqrt, eventually_ge_atTop 1] with k hk hk1
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk1
  exact_mod_cast hk.trans (Real.sqrt_le_self_iff.mpr (.inr h))

theorem lead_odd {k : ℕ} (h : 2 * cut k ≤ k) (hk : Odd k) : Odd (lead k) :=
  Nat.Odd.sub_even h hk (even_two_mul _)

theorem upper_orders :
    ∀ᶠ k in atTop, |(lead k:ℝ) - k| ≤ √(k:ℝ) ∧ ((2 * cut k : ℕ) : ℝ) ≤ √(k:ℝ) := by
  filter_upwards [cut_le,cut_sqrt] with k hle hs
  refine ⟨?_, hs⟩
  rw [lead, Nat.cast_sub hle, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact hs

theorem cut_exp_le :
    ∀ᶠ k in atTop, ∀ B : ℝ, 1/2 ≤ B → B ≤ 1 →
      exp (-((2 * cut k : ℕ) : ℝ) * edge k / B) ≤ 1 / (k:ℝ) := by
  filter_upwards [log_nat_top.eventually_gt_atTop 0,eventually_gt_atTop 0] with k hk hk0
  intro B hb hB
  have hp : 0 < B := by linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hc : (log (k:ℝ))^3 ≤ (cut k:ℝ) := Nat.le_ceil _
  have he : log (k:ℝ) * B ≤ ((2 * cut k : ℕ) : ℝ) * edge k := by
    calc
      _ ≤ log (k:ℝ) := mul_le_of_le_one_right hk.le hB
      _ = (log (k:ℝ))^3 * edge k := by unfold edge; field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by unfold edge; positivity)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (cut k)]
  calc
    _ ≤ exp (-log (k:ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hp, neg_mul, neg_mul]
      exact neg_le_neg he
    _ = _ := by rw [exp_neg, exp_log hk', one_div]

end
end ConstrainedZeta.Hidden.Endpoint
