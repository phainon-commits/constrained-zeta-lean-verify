import Analysis.EndpointIntegral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Volume II A §2.3, A5. Ordered Lobatto nodes and the endpoint test. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Finset Real
noncomputable section

variable {k : ℕ} {δ B : ℝ}

/-- The affine image of the Chebyshev–Lobatto grid, ordered from left to right. -/
def lobatto (k : ℕ) (δ B : ℝ) (j : Fin (k+1)) : ℝ :=
  δ + (B-δ) * (1 - cos ((j.val : ℝ) * π / k)) / 2

@[simp] theorem lobatto_zero (k : ℕ) (δ B : ℝ) : lobatto k δ B 0 = δ := by
  simp [lobatto]

theorem lobatto_last (hk : 0 < k) (δ B : ℝ) : lobatto k δ B (Fin.last k) = B := by
  have h : (k : ℝ) ≠ 0 := by positivity
  have he : (k : ℝ) * π / k = π := by field_simp
  rw [lobatto, Fin.val_last, he, cos_pi]
  ring

theorem lobatto_strictMono (hk : 0 < k) (hB : δ < B) : StrictMono (lobatto k δ B) := by
  intro i j hij
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h₁ : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  have h₂ : (j.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have h₃ : (j.val : ℝ) * π / k ≤ π := by
    rw [div_le_iff₀ hp, mul_comm π]
    exact mul_le_mul_of_nonneg_right h₂ pi_pos.le
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ (i.val : ℝ) * π / k) h₃
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h₁ pi_pos) hp)
  unfold lobatto
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hc _) (sub_pos.mpr hB)) (by norm_num)) _

theorem lobatto_mem (hk : 0 < k) (hB : δ < B) (j : Fin (k+1)) :
    lobatto k δ B j ∈ Set.Icc δ B := by
  have h := (lobatto_strictMono hk hB).monotone
  constructor
  · simpa only [lobatto_zero] using h (Fin.zero_le j)
  · simpa only [lobatto_last hk] using h (Fin.le_last j)

theorem cheb_cos (n : ℕ) (x : ℝ) : cheb n (cos x) = cos (n * x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [cheb_add_two, h₀, h₁, sub_eq_iff_eq_add, Real.cos_add_cos,
      show (((n + 2 : ℕ) : ℝ) * x + (n:ℝ) * x) / 2 = ((n + 1 : ℕ) : ℝ) * x by
        push_cast; ring,
      show (((n + 2 : ℕ) : ℝ) * x - (n:ℝ) * x) / 2 = x by push_cast; ring]
    ring

theorem endpoint_lobatto (hk : 0 < k) (hB : δ < B) (j : Fin (k+1)) :
    endpoint k δ B (lobatto k δ B j) = if Even j.val then 1 else 0 := by
  have h : (k : ℝ) ≠ 0 := by positivity
  have h₁ : (B+δ-2*lobatto k δ B j)/(B-δ) = cos ((j.val : ℝ) * π / k) := by
    rw [div_eq_iff (sub_pos.mpr hB).ne', lobatto]
    ring
  have h₂ : (k:ℝ) * ((j.val:ℝ) * π / k) = j.val * π := by field_simp
  rw [endpoint, h₁, cheb_cos, h₂, cos_nat_mul_pi]
  rcases Nat.even_or_odd j.val with he | ho
  · rw [if_pos he, he.neg_one_pow]
    norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]
    norm_num

/-- The real-valued Lagrange basis at an ordered grid. -/
def gridBasis (v : Fin (k+1) → ℝ) (j : Fin (k+1)) (x : ℝ) : ℝ :=
  ∏ i ∈ univ.erase j, (x - v i) / (v j - v i)

private theorem gridBasis_signed (v : Fin (k+1) → ℝ) (j : Fin (k+1)) (x : ℝ) :
    (-1 : ℝ)^j.val * gridBasis v j x =
      ∏ i ∈ univ.erase j, (if i < j then (-1 : ℝ) else 1) * ((x-v i)/(v j-v i)) := by
  have h : (univ.erase j).filter (fun i => i < j) = Iio j := by
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  rw [gridBasis, prod_mul_distrib, ← prod_filter, h, prod_const, Fin.card_Iio]

theorem gridBasis_sign {v : Fin (k+1) → ℝ} (hv : StrictMono v) (j : Fin (k+1))
    {x : ℝ} (hx : x ≤ v 0) : 0 ≤ (-1 : ℝ)^j.val * gridBasis v j x := by
  rw [gridBasis_signed]
  apply prod_nonneg
  intro i hi
  have hxi := sub_nonpos.mpr (hx.trans (hv.monotone (Fin.zero_le i)))
  rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with hij | hji
  · rw [if_pos hij, neg_one_mul]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hxi (sub_nonneg.mpr (hv hij).le))
  · rw [if_neg hji.not_gt, one_mul]
    exact div_nonneg_of_nonpos hxi (sub_nonpos.mpr (hv hji).le)

theorem gridBasis_strict_sign {v : Fin (k+1) → ℝ} (hv : StrictMono v) (j : Fin (k+1))
    {x : ℝ} (hx : x < v 0) : 0 < (-1 : ℝ)^j.val * gridBasis v j x := by
  rw [gridBasis_signed]
  apply prod_pos
  intro i hi
  have hxi := sub_neg.mpr (hx.trans_le (hv.monotone (Fin.zero_le i)))
  rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with hij | hji
  · rw [if_pos hij, neg_one_mul]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hxi (sub_pos.mpr (hv hij)))
  · rw [if_neg hji.not_gt, one_mul]
    exact div_pos_of_neg_of_neg hxi (sub_neg.mpr (hv hji))

theorem lobatto_sign (hk : 0 < k) (hB : δ < B) (j : Fin (k+1))
    {x : ℝ} (hx : x ≤ δ) : 0 ≤ (-1 : ℝ)^j.val * gridBasis (lobatto k δ B) j x :=
  gridBasis_sign (lobatto_strictMono hk hB) j (by simpa only [lobatto_zero] using hx)

theorem lobatto_strict_sign (hk : 0 < k) (hB : δ < B) (j : Fin (k+1))
    {x : ℝ} (hx : x < δ) : 0 < (-1 : ℝ)^j.val * gridBasis (lobatto k δ B) j x :=
  gridBasis_strict_sign (lobatto_strictMono hk hB) j (by simpa only [lobatto_zero] using hx)

open Polynomial

/-- The polynomial whose evaluation is the signed basis product used above. -/
def gridBasisPoly (v : Fin (k+1) → ℝ) (j : Fin (k+1)) : Polynomial ℝ :=
  ∏ i ∈ univ.erase j, (X - C (v i)) * C (v j - v i)⁻¹

theorem eval_gridBasisPoly (v : Fin (k+1) → ℝ) (j : Fin (k+1)) (x : ℝ) :
    (gridBasisPoly v j).eval x = gridBasis v j x := by
  simp only [gridBasisPoly, eval_prod, eval_mul, eval_C, eval_sub, eval_X, gridBasis, div_eq_mul_inv]

theorem natDegree_gridBasisPoly (v : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    (gridBasisPoly v j).natDegree ≤ k := by
  unfold gridBasisPoly
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ univ.erase j, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      exact (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le natDegree_X_le (by simp)))
    _ = k := by simp [card_erase_of_mem]

theorem gridBasis_self {v : Fin (k+1) → ℝ} (hv : Function.Injective v) (j : Fin (k+1)) :
    gridBasis v j (v j) = 1 := by
  apply prod_eq_one
  intro i hi
  exact div_self (sub_ne_zero.mpr (hv.ne (mem_erase.mp hi).1.symm))

theorem gridBasis_other (v : Fin (k+1) → ℝ) {i j : Fin (k+1)} (h : i ≠ j) :
    gridBasis v j (v i) = 0 := by
  unfold gridBasis
  exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ i⟩) (by simp)

/-- Interpolation on a grid of k + 1 distinct real nodes. -/
theorem grid_interpolate {v : Fin (k+1) → ℝ} (hv : Function.Injective v)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) (x : ℝ) :
    ∑ j, P.eval (v j) * gridBasis v j x = P.eval x := by
  let Q := ∑ j, C (P.eval (v j)) * gridBasisPoly v j
  have he (t : ℝ) : Q.eval t = ∑ j, P.eval (v j) * gridBasis v j t := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_gridBasisPoly]
  have hQ : Q.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (natDegree_gridBasisPoly v i)
  have h : Q = P := by
    apply eq_of_natDegree_lt_card_of_eval_eq Q P hv
    · intro i
      rw [he, sum_eq_single i]
      · rw [gridBasis_self hv, mul_one]
      · intro j _ hji
        rw [gridBasis_other v hji.symm, mul_zero]
      · simp
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le hQ hP)
  exact (he x).symm.trans (congrArg (Polynomial.eval x) h)

theorem lobatto_interpolate (hk : 0 < k) (hB : δ < B)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) (x : ℝ) :
    ∑ j, P.eval (lobatto k δ B j) * gridBasis (lobatto k δ B) j x = P.eval x :=
  grid_interpolate (lobatto_strictMono hk hB).injective P hP x

theorem lobatto_endpoint_sum (hk : 0 < k) (hB : δ < B) (x : ℝ) :
    ∑ j : Fin (k+1), (if Even j.val then gridBasis (lobatto k δ B) j x else 0) =
      endpoint k δ B x := by
  have h := lobatto_interpolate hk hB (endpointPolynomial k δ B)
    (natDegree_endpointPolynomial k δ B) x
  simpa only [eval_endpointPolynomial, endpoint_lobatto hk hB, ite_mul, one_mul, zero_mul] using h

open MeasureTheory
variable {L : ℝ}

/-- One-dimensional signed interpolation masses for the missing baseline on [0, δ]. -/
def lobattoWeight (k : ℕ) (δ B L : ℝ) (j : Fin (k+1)) : ℝ :=
  (∫ x in (0:ℝ)..δ, gridBasis (lobatto k δ B) j x) / L

theorem lobattoWeight_sign (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (j : Fin (k+1)) : 0 ≤ (-1 : ℝ)^j.val * lobattoWeight k δ B L j := by
  rw [lobattoWeight, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  exact div_nonneg (intervalIntegral.integral_nonneg hδ fun _ hx => lobatto_sign hk hB j hx.2) hL.le

theorem lobattoWeight_even (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (j : Fin (k+1)) (he : Even j.val) : 0 ≤ lobattoWeight k δ B L j := by
  simpa only [he.neg_one_pow, one_mul] using lobattoWeight_sign hk hδ hB hL j

theorem lobattoWeight_odd (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (j : Fin (k+1)) (ho : Odd j.val) : lobattoWeight k δ B L j ≤ 0 := by
  simpa only [ho.neg_one_pow, neg_one_mul, neg_nonneg] using lobattoWeight_sign hk hδ hB hL j

theorem lobattoWeight_eval (hk : 0 < k) (hB : δ < B) (L : ℝ)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) :
    ∑ j, lobattoWeight k δ B L j * P.eval (lobatto k δ B j) =
      (∫ x in (0:ℝ)..δ, P.eval x) / L := by
  let v := lobatto k δ B
  have hi (j : Fin (k+1)) : IntervalIntegrable (gridBasis v j) volume 0 δ := by
    apply Continuous.intervalIntegrable
    unfold gridBasis
    fun_prop
  have hs (j : Fin (k+1)) (_ : j ∈ univ) := (hi j).const_mul (P.eval (v j))
  calc
    _ = (∑ j, ∫ x in (0:ℝ)..δ, P.eval (v j) * gridBasis v j x) / L := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul, lobattoWeight, mul_comm, mul_div_assoc]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum hs]
      simp_rw [show ∀ x, ∑ j, P.eval (v j) * gridBasis v j x = P.eval x from
        lobatto_interpolate hk hB P hP]

theorem lobattoWeight_moment (hk : 0 < k) (hB : δ < B) (L : ℝ) (i : ℕ) (hi : i ≤ k) :
    ∑ j, lobattoWeight k δ B L j * (lobatto k δ B j)^i =
      (∫ x in (0:ℝ)..δ, x^i) / L := by
  simpa only [eval_pow, eval_X] using
    lobattoWeight_eval hk hB L (X^i) (by simpa only [natDegree_X_pow] using hi)

theorem lobattoWeight_endpoint (hk : 0 < k) (hB : δ < B) (L : ℝ) :
    ∑ j : Fin (k+1), (if Even j.val then lobattoWeight k δ B L j else 0) =
      (∫ x in (0:ℝ)..δ, endpoint k δ B x) / L := by
  simpa only [eval_endpointPolynomial, endpoint_lobatto hk hB, mul_ite, mul_one, mul_zero] using
    lobattoWeight_eval hk hB L (endpointPolynomial k δ B) (natDegree_endpointPolynomial k δ B)

theorem lobattoWeight_J (hk : 0 < k) (hδ : 0 < δ) (hB : δ < 1) (hL : 0 < L) :
    ∑ j : Fin (k+1), (if Even j.val then lobattoWeight k δ 1 L j else 0) = J k 1 L δ := by
  rw [lobattoWeight_endpoint hk hB, J_eq_model hk (by norm_num) hL hδ hB]
  simp only [model, density, pow_zero, mul_one, Nat.cast_one, Nat.sub_self, pow_one,
    one_div, ← div_eq_mul_inv, intervalIntegral.integral_div]

end
end ConstrainedZeta.Hidden.Endpoint
