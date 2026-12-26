import Analysis.LowerRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Volume II A §2.4. Finite differences of powers give the inverse slope
estimate across jumps, without a differentiability assumption on the measure. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

variable {d : ℕ} {u v p c : ℝ}

theorem unit_power_diff (d : ℕ) (hv : 0 ≤ v) (h : v ≤ u) (hu : u ≤ 1) :
    u^d-v^d ≤ d*(u-v) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ (hv.trans h) hu (n:=n))
      (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_left ih hv
    have h₃ := mul_le_mul_of_nonneg_right (h.trans hu)
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h))
    linarith only [h₁,h₂,h₃]

theorem power_incr_mono (d : ℕ) (hv : 0 ≤ v) (hp : v ≤ p) (hc : 0 ≤ c) :
    (v+c)^d-v^d ≤ (p+c)^d-p^d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hv hc) (add_le_add_left hp c) n) hc
    have h₂ := mul_le_mul ih hp hv
      (sub_nonneg.mpr (pow_le_pow_left₀ (hv.trans hp) (le_add_of_nonneg_right hc) n))
    linarith only [h₁,h₂]

theorem tailRoot_near (μ : Measure ℝ) [IsProbabilityMeasure μ] (hd : 0 < d)
    {x y : ℝ} (hxy : x ≤ y)
    (h : μ.real (Ioi y) + d*c ≤ μ.real (Ioi x)) :
    tailRoot μ d y + c ≤ tailRoot μ d x := by
  have hu : tailRoot μ d x ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hd.ne' zero_le_one
    rw [one_pow,tailRoot_pow _ hd]
    simpa [measureReal_def] using (measureReal_mono (μ:=μ) (subset_univ (Ioi x)))
  have hv : tailRoot μ d y ≤ tailRoot μ d x := by
    apply le_of_pow_le_pow_left₀ hd.ne' (tailRoot_nonneg _ _ _)
    rw [tailRoot_pow _ hd,tailRoot_pow _ hd]
    exact measureReal_mono (Ioi_subset_Ioi hxy)
  have he := unit_power_diff d (tailRoot_nonneg _ _ _) hv hu
  rw [tailRoot_pow _ hd, tailRoot_pow _ hd] at he
  have hdc : (d:ℝ)*c ≤ d*(tailRoot μ d x-tailRoot μ d y) := by linarith
  exact (le_sub_iff_add_le'.mp ((mul_le_mul_iff_right₀ (by positivity : 0 < (d:ℝ))).mp hdc))

theorem tailRoot_far (μ : Measure ℝ) (hd : 0 < d) {x y : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hy : μ.real (Ioi y) ≤ p^d)
    (h : μ.real (Ioi y) + ((p+c)^d-p^d) ≤ μ.real (Ioi x)) :
    tailRoot μ d y + c ≤ tailRoot μ d x := by
  have hv : tailRoot μ d y ≤ p := by
    apply le_of_pow_le_pow_left₀ hd.ne' hp
    rwa [tailRoot_pow _ hd]
  have he := power_incr_mono d (tailRoot_nonneg _ _ _) hv hc
  rw [tailRoot_pow _ hd] at he
  apply le_of_pow_le_pow_left₀ hd.ne' (tailRoot_nonneg _ _ _)
  rw [tailRoot_pow _ hd]
  linarith

end
end ConstrainedZeta.Hidden.Endpoint
