import Analysis.A5Nodes
import Mathlib.Algebra.Polynomial.Derivative

/-! Volume II A §2.3. Node polynomial and exact slopes, including both boundary nodes. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Polynomial Real
noncomputable section

private def wave : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | n+1 => (X * (wave n).1 + (X^2 - 1) * (wave n).2, (wave n).1 + X * (wave n).2)

private def T (n : ℕ) := (wave n).1
private def U (n : ℕ) := (wave n).2
def nodePoly (n : ℕ) : Polynomial ℝ := (X^2-1) * U n

private theorem stepT (n : ℕ) : T (n+1) = X*T n + nodePoly n := rfl
private theorem stepU (n : ℕ) : U (n+1) = T n + X*U n := rfl

private theorem slopes (n : ℕ) :
    derivative (T n) = (n:Polynomial ℝ) * U n ∧
    (X^2-1) * derivative (U n) = (n:Polynomial ℝ) * T n - X * U n := by
  induction n with
  | zero =>
    change derivative (1:Polynomial ℝ) = _ * 0 ∧
      (X^2-1) * derivative (0:Polynomial ℝ) = _ * 1 - X * 0
    simp
  | succ n ih =>
    rw [stepT, stepU, nodePoly, Nat.cast_succ]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_sub,
      derivative_one, derivative_X_sq, map_ofNat, ih.1]
    constructor
    · linear_combination ih.2
    · linear_combination X * ih.2

private theorem wave_angle (n : ℕ) (t : ℝ) :
    (T n).eval (cos t) = cos (n*t) ∧ sin t * (U n).eval (cos t) = sin (n*t) := by
  induction n with
  | zero =>
    change eval _ (1:Polynomial ℝ) = _ ∧ sin t * eval _ (0:Polynomial ℝ) = _
    simp
  | succ n ih =>
    rw [stepT, stepU, nodePoly, Nat.cast_succ, add_mul, one_mul, cos_add, sin_add]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, ih.1]
    rw [show cos t ^ 2 - 1 = -(sin t)^2 by linarith [sin_sq_add_cos_sq t]]
    constructor
    · linear_combination -sin t * ih.2
    · linear_combination cos t * ih.2

private theorem degree_wave (n : ℕ) : (T (n+1)).natDegree ≤ n+1 ∧
    (U (n+1)).natDegree ≤ n := by
  induction n with
  | zero =>
    rw [stepT, stepU, nodePoly]
    change (X*1+(X^2-1)*(0:Polynomial ℝ)).natDegree ≤ 0+1 ∧
      (1+X*(0:Polynomial ℝ)).natDegree ≤ 0
    simp
  | succ n ih =>
    rw [stepT (n+1), stepU (n+1), nodePoly]
    have ht := ih.1
    have hu := ih.2
    constructor
    · apply (natDegree_add_le _ _).trans
      refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
      · rw [natDegree_X]
        omega
      · have h : (X^2-1:Polynomial ℝ).natDegree ≤ 2 :=
          (natDegree_sub_le _ _).trans (by simp)
        omega
    · apply (natDegree_add_le _ _).trans
      refine max_le ht (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      omega

theorem degree_nodePoly {k : ℕ} (hk : 0 < k) : (nodePoly k).natDegree ≤ k+1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : (X^2-1:Polynomial ℝ).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hu := (degree_wave n).2
  exact natDegree_mul_le.trans ((Nat.add_le_add h hu).trans (by omega))

private theorem node_slope (k : ℕ) (z : ℝ) (hz : (nodePoly k).eval z = 0)
    (ht : |(T k).eval z| = 1) :
    |(derivative (nodePoly k)).eval z| = if z^2=1 then 2*(k:ℝ) else k := by
  have hu := congrArg (eval z) (slopes k).2
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast] at hu
  rw [nodePoly, derivative_mul, derivative_sub, derivative_X_sq, derivative_one]
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_zero]
  split
  next h =>
    have hh : z * (U k).eval z = k * (T k).eval z := by
      rw [h,sub_self,zero_mul] at hu
      linarith
    rw [h]
    convert congrArg (fun r : ℝ => 2*(k:ℝ)*r) ht using 1
    · rw [show (2*z-0)*(U k).eval z + (1-1)*(derivative (U k)).eval z =
        2*(k:ℝ)*(T k).eval z by linear_combination 2 * hh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))]
    · ring
  next h =>
    have hh : (U k).eval z = 0 := by
      simp only [nodePoly,eval_mul,eval_sub,eval_pow,eval_X,eval_one] at hz
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
    rw [hh,mul_zero,zero_add,hu,hh,mul_zero,sub_zero,abs_mul,ht,mul_one,abs_of_nonneg (by positivity)]

theorem node_angle {k : ℕ} (hk : 0 < k) (j : Fin (k+1)) :
    let z := cos ((j.val:ℝ)*π/k)
    (nodePoly k).eval z = 0 ∧
    |(derivative (nodePoly k)).eval z| = if z^2=1 then 2*(k:ℝ) else k := by
  let t := (j.val:ℝ)*π/k
  have he : (k:ℝ) * t = j.val * π := by unfold t; field_simp
  have hw := wave_angle k t
  rw [he, cos_nat_mul_pi, sin_nat_mul_pi] at hw
  have hz : (nodePoly k).eval (cos t) = 0 := by
    simp only [nodePoly,eval_mul,eval_sub,eval_pow,eval_X,eval_one]
    rw [show cos t ^ 2 - 1 = -(sin t)^2 by linarith [sin_sq_add_cos_sq t]]
    linear_combination -sin t * hw.2
  exact ⟨hz,node_slope k _ hz (by rw [hw.1, abs_pow, abs_neg, abs_one, one_pow])⟩

end
end ConstrainedZeta.Hidden.Endpoint
