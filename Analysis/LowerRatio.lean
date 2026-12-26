import Analysis.LowerNodes

/-! Barycentric ratios for Lobatto interpolation without division at a grid point. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Polynomial Real Finset
noncomputable section
variable {k : ℕ} {δ B x a : ℝ}

theorem node_interpolation {v : Fin (k+1) → ℝ} (hv : Function.Injective v)
    (P : Polynomial ℝ) (hp : P.natDegree ≤ k+1) (hz : ∀ i, P.eval (v i) = 0)
    (j : Fin (k+1)) (x : ℝ) :
    P.eval x = (x-v j) * (derivative P).eval (v j) * gridBasis v j x := by
  have h : X - C (v j) ∣ P := dvd_iff_isRoot.mpr (hz j)
  obtain ⟨Q,rfl⟩ := h
  have hq : Q.natDegree ≤ k := by
    by_cases hh : Q = 0
    · simp [hh]
    rw [natDegree_mul (X_sub_C_ne_zero _) hh, natDegree_X_sub_C] at hp
    omega
  have he := grid_interpolate hv Q hq x
  rw [sum_eq_single j] at he
  · rw [derivative_mul, derivative_X_sub_C]
    simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,one_mul]
    rw [← he,mul_assoc]
  · intro i _ hi
    have hu := hz i
    rw [eval_mul,eval_sub,eval_X,eval_C] at hu
    rw [(mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr (hv.ne hi)),zero_mul]
  · simp

theorem lobatto_distance_identity (hk : 0 < k) (hB : δ < B)
    (j : Fin (k+1)) (x : ℝ) :
    let v := lobatto k δ B
    let z := cos ((j.val:ℝ)*π/k)
    |x-v j| * (if z^2=1 then (2:ℝ) else 1) * |gridBasis v j x| =
      |x-δ| * 2 * |gridBasis v 0 x| := by
  let S : Polynomial ℝ := C ((B+δ)/(B-δ)) - C (2/(B-δ)) * X
  let P := (nodePoly k).comp S
  have hs : S.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hp : P.natDegree ≤ k+1 :=
    natDegree_comp_le.trans ((Nat.mul_le_mul (degree_nodePoly hk) hs).trans (by simp))
  have he (i : Fin (k+1)) : S.eval (lobatto k δ B i) = cos ((i.val:ℝ)*π/k) := by
    simp only [S,eval_sub,eval_mul,eval_X,eval_C,lobatto]
    have := sub_pos.mpr hB
    field_simp
    ring
  have hz (i : Fin (k+1)) : P.eval (lobatto k δ B i) = 0 := by
    unfold P
    rw [eval_comp, he]
    exact (node_angle hk i).1
  have hder (i : Fin (k+1)) : |(derivative P).eval (lobatto k δ B i)| =
      2/(B-δ) * (k:ℝ) * (if cos ((i.val:ℝ)*π/k)^2=1 then (2:ℝ) else 1) := by
    have hd : derivative S = -C (2/(B-δ)) := by simp [S,derivative_mul]
    unfold P
    rw [derivative_comp,hd,eval_mul,eval_neg,eval_C,eval_comp, he, abs_mul,
      abs_neg,abs_of_pos (div_pos (by norm_num) (sub_pos.mpr hB)), (node_angle hk i).2]
    split <;> ring
  have h (i : Fin (k+1)) := node_interpolation (lobatto_strictMono hk hB).injective P hp hz i x
  have hh := congrArg abs ((h j).symm.trans (h 0))
  simp only [abs_mul,hder,Fin.val_zero,Nat.cast_zero,zero_mul,zero_div,cos_zero,one_pow,
    if_true] at hh
  rw [lobatto_zero] at hh
  have hn : 2/(B-δ) * (k:ℝ) ≠ 0 := by have := sub_pos.mpr hB; positivity
  dsimp only
  apply mul_left_cancel₀ hn
  linear_combination hh

theorem lobatto_basis_bound (hk : 0 < k) (hB : δ < B)
    (j : Fin (k+1)) (hx : x ∈ Set.Icc 0 δ) (ha : δ < a) (hj : a ≤ lobatto k δ B j) :
    |gridBasis (lobatto k δ B) j x| ≤ 2*δ/a * gridBasis (lobatto k δ B) 0 x := by
  have h0 : 0 ≤ gridBasis (lobatto k δ B) 0 x := by
    simpa using lobatto_sign hk hB 0 hx.2
  have he := lobatto_distance_identity hk hB j x
  dsimp only at he
  have hv := hx.2.trans_lt (ha.trans_le hj)
  rw [abs_of_nonpos (sub_nonpos.mpr hv.le),abs_of_nonpos (sub_nonpos.mpr hx.2),
    abs_of_nonneg h0, neg_sub, neg_sub] at he
  have h1 : (lobatto k δ B j-x) * |gridBasis (lobatto k δ B) j x| ≤
      (δ-x)*2*gridBasis (lobatto k δ B) 0 x := by
    rw [← he]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_mul_of_one_le_right (sub_nonneg.mpr hv.le)
    split <;> norm_num
  have hp := (hx.1.trans hx.2).trans_lt ha
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  refine h1.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h0
  rw [← mul_div_assoc,le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hj (hx.1.trans hx.2), mul_le_mul_of_nonneg_left ha.le hx.1]

end
end ConstrainedZeta.Hidden.Endpoint
