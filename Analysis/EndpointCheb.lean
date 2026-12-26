import Analysis.HiddenModel
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Volume II A §2.1. The shifted Chebyshev endpoint weight and its interval bounds. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
noncomputable section

/-- Evaluation of the first-kind Chebyshev polynomial by its recurrence. -/
def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * cheb (k + 1) x - cheb k x

@[simp] theorem cheb_zero (x : ℝ) : cheb 0 x = 1 := rfl

@[simp] theorem cheb_one (x : ℝ) : cheb 1 x = x := rfl

theorem cheb_add_two (k : ℕ) (x : ℝ) :
    cheb (k + 2) x = 2 * x * cheb (k + 1) x - cheb k x := rfl

/-- The endpoint weight on the interval from zero to B. -/
def endpoint (n : ℕ) (δ B x : ℝ) : ℝ :=
  (1 + cheb n ((B + δ - 2 * x) / (B - δ))) / 2

theorem continuous_cheb (n : ℕ) : Continuous (cheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n h₀ h₁ =>
    change Continuous (fun x : ℝ => 2 * x * cheb (n + 1) x - cheb n x)
    exact ((continuous_const.mul continuous_id).mul h₁).sub h₀

theorem continuous_endpoint (n : ℕ) (δ B : ℝ) : Continuous (endpoint n δ B) := by
  unfold endpoint
  exact (continuous_const.add ((continuous_cheb n).comp
    ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _))).div_const _

private theorem cheb_energy (n : ℕ) (x : ℝ) :
    cheb n x ^ 2 + cheb (n + 1) x ^ 2 - 2 * x * cheb n x * cheb (n + 1) x =
      1 - x ^ 2 := by
  induction n with
  | zero => simp only [Nat.zero_add, cheb_zero, cheb_one]; ring
  | succ n ih =>
    rw [cheb_add_two]
    linear_combination ih

private theorem cheb_eq_pow_of_sq_eq_one (x : ℝ) (hx : x ^ 2 = 1) (n : ℕ) :
    cheb n x = x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [cheb_add_two, h₀, h₁]
    calc
      2 * x * x ^ (n + 1) - x ^ n = (2 * x ^ 2 - 1) * x ^ n := by
        rw [pow_succ]; ring
      _ = x ^ (n + 2) := by
        rw [pow_add, hx]; ring

theorem abs_cheb_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |cheb n x| ≤ 1 := by
  have hx2 : x ^ 2 ≤ 1 := by simpa using sq_le_sq' hx.1 hx.2
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · have hp : 0 < 1 - x ^ 2 := sub_pos.mpr hlt
    have hmul : (1 - x ^ 2) * cheb n x ^ 2 ≤ (1 - x ^ 2) * 1 := by
      have hs := sq_nonneg (cheb (n + 1) x - x * cheb n x)
      nlinarith only [hs, cheb_energy n x]
    have hc : cheb n x ^ 2 ≤ 1 := le_of_not_gt fun h => (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left h hp)
    have hc' : cheb n x ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hc
    simpa using sq_le_sq.mp hc'
  · have h : |x| ≤ 1 := abs_le.mpr hx
    rw [cheb_eq_pow_of_sq_eq_one x heq, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h

private theorem cheb_step (n : ℕ) (x : ℝ) :
    cheb (n + 2) x - cheb (n + 1) x =
    (cheb (n + 1) x - cheb n x) + 2 * (x - 1) * cheb (n + 1) x := by
  rw [cheb_add_two]
  ring

private theorem cheb_compare (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    1 ≤ cheb n x ∧ cheb n x ≤ cheb n y ∧
    0 ≤ cheb (n + 1) x - cheb n x ∧
    cheb (n + 1) x - cheb n x ≤ cheb (n + 1) y - cheb n y := by
  induction n with
  | zero => simp only [Nat.zero_add, cheb_zero, cheb_one]; exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    have h₅ : 1 ≤ cheb (n + 1) x := by linarith
    have h₆ : cheb (n + 1) x ≤ cheb (n + 1) y := by linarith
    have hx₀ : 0 ≤ 2 * (x - 1) := by linarith
    have hp := mul_le_mul (show 2 * (x - 1) ≤ 2 * (y - 1) by linarith) h₆
      (show 0 ≤ cheb (n + 1) x by linarith) (show 0 ≤ 2 * (y - 1) by linarith)
    refine ⟨h₅, h₆, ?_, ?_⟩
    · rw [cheb_step]
      exact add_nonneg h₃ (mul_nonneg hx₀ (by linarith))
    · rw [cheb_step, cheb_step]
      exact add_le_add h₄ hp

theorem one_le_cheb (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ cheb n x :=
  (cheb_compare n hx le_rfl).1

theorem cheb_monotoneOn (n : ℕ) : MonotoneOn (cheb n) (Set.Ici 1) :=
  fun _ hx _ _ hxy => (cheb_compare n hx hxy).2.1

private theorem shifted_mem_Icc {δ B x : ℝ} (hδB : δ < B) (hx : x ∈ Set.Icc δ B) :
    (B + δ - 2 * x) / (B - δ) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(le_div_iff₀ (sub_pos.mpr hδB)).mpr (by linarith [hx.2]),
    (div_le_iff₀ (sub_pos.mpr hδB)).mpr (by linarith [hx.1])⟩

theorem endpoint_nonneg (n : ℕ) {δ B x : ℝ} (hδB : δ < B)
    (hx : x ∈ Set.Icc (0 : ℝ) B) : 0 ≤ endpoint n δ B x := by
  by_cases hδx : δ ≤ x
  · have hb := (abs_le.mp (abs_cheb_le_one n (shifted_mem_Icc hδB ⟨hδx, hx.2⟩))).1
    unfold endpoint
    linarith
  · have hv : 1 ≤ (B + δ - 2 * x) / (B - δ) :=
      (le_div_iff₀ (sub_pos.mpr hδB)).mpr (by linarith)
    have hb := one_le_cheb n hv
    unfold endpoint
    linarith

theorem endpoint_le_one (n : ℕ) {δ B x : ℝ} (hδB : δ < B)
    (hx : x ∈ Set.Icc δ B) : endpoint n δ B x ≤ 1 := by
  have hb := (abs_le.mp (abs_cheb_le_one n (shifted_mem_Icc hδB hx))).2
  unfold endpoint
  linarith

theorem endpoint_antitoneOn (n : ℕ) {δ B : ℝ} (hδB : δ < B) :
    AntitoneOn (endpoint n δ B) (Set.Icc 0 δ) := by
  intro x hx y hy hxy
  have hden := sub_pos.mpr hδB
  have hx' : (B + δ - 2 * x) / (B - δ) ∈ Set.Ici (1 : ℝ) :=
    (le_div_iff₀ hden).mpr (by linarith [hx.2])
  have hy' : (B + δ - 2 * y) / (B - δ) ∈ Set.Ici (1 : ℝ) :=
    (le_div_iff₀ hden).mpr (by linarith [hy.2])
  have hv : (B + δ - 2 * y) / (B - δ) ≤ (B + δ - 2 * x) / (B - δ) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hb := cheb_monotoneOn n hy' hx' hv
  unfold endpoint
  linarith

end
end ConstrainedZeta.Hidden.Endpoint


