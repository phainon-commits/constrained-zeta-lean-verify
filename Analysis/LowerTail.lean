import Analysis.LowerRatio
import Analysis.LowerWeights

/-! Volume II A §2.3. Tail bounds for both signs of the interpolation measure. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section

variable {k d : ℕ} {L δ B a : ℝ}

theorem lowerWeight_tail (hk : 0 < k) (hL : 0 < L) (hδ : 0 ≤ δ) (hB : δ < B)
    (ha : δ < a) (d : ℕ) (j : Fin (k+1)) (hj : a ≤ lobatto k δ B j) :
    |lowerWeight k d L δ B j| ≤ 2*δ/a * model k 0 d L δ B := by
  have h0 : lowerWeight k d L δ B 0 ≤ model k 0 d L δ B := by
    rw [← lowerPlus_mass hk hB, ← lowerPlus_zero]
    exact single_le_sum (fun i _ => lowerPlus_nonneg hk hδ hB hL d i) (mem_univ 0)
  have hp := hδ.trans_lt ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2*δ/a))
  rw [lowerWeight,lowerWeight,← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hδ).trans
  apply intervalIntegral.integral_mono_on hδ
    (lowerWeight_integrable k d L δ B j).abs
    ((lowerWeight_integrable k d L δ B 0).const_mul _)
  intro x hx
  have hdens : 0 ≤ density d L x := by
    have := hx.1
    unfold density
    positivity
  rw [abs_mul,abs_of_nonneg hdens,mul_left_comm (2*δ/a)]
  exact mul_le_mul_of_nonneg_left (lobatto_basis_bound hk hB j hx ha hj) hdens

theorem lowerWeight_sum_tail (hk : 0 < k) (hL : 0 < L) (hδ : 0 ≤ δ) (hB : δ < B)
    (ha : δ < a) (d : ℕ) (w : Fin (k+1) → ℝ)
    (hw : ∀ j, w j ≤ |lowerWeight k d L δ B j|) :
    (∑ j, if a ≤ lobatto k δ B j then w j else 0) ≤
      2*((k:ℝ)+1)*δ*model k 0 d L δ B/a := by
  have hJ : 0 ≤ model k 0 d L δ B := by
    rw [← lowerPlus_mass hk hB]
    exact sum_nonneg fun i _ => lowerPlus_nonneg hk hδ hB hL d i
  have hp := hδ.trans_lt ha
  calc
    _ ≤ ∑ _j : Fin (k+1), 2*δ/a * model k 0 d L δ B := by
      apply sum_le_sum
      intro j _
      split
      · rename_i hj
        exact (hw j).trans (lowerWeight_tail hk hL hδ hB ha d j hj)
      · positivity
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

end
end ConstrainedZeta.Hidden.Endpoint
