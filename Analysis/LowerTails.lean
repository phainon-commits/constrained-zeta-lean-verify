import Analysis.LowerAtoms
import Analysis.LowerTail

/-! Both atomic measures obey the same far-tail bound, including a possible atom at a. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset Set
noncomputable section

variable {k d : ℕ} {L δ B a : ℝ}

theorem lowerLaw_tails (hk : 0 < k) (hL : 0 < L) (hδ : 0 ≤ δ) (hB : δ < B)
    (ha : δ < a) (d : ℕ) :
    (plusLaw k d L δ B).real (Ici a) ≤ 2*((k:ℝ)+1)*δ*model k 0 d L δ B/a ∧
    (minusLaw k d L δ B).real (Ici a) ≤ 2*((k:ℝ)+1)*δ*model k 0 d L δ B/a := by
  rw [plusLaw, minusLaw, atomicLaw_real _ (lowerPlus_nonneg hk hδ hB hL d) measurableSet_Ici,
    atomicLaw_real _ (lowerMinus_nonneg hk hδ hB hL d) measurableSet_Ici]
  exact ⟨lowerWeight_sum_tail hk hL hδ hB ha d _ (lowerPlus_le_abs k d L δ B),
    lowerWeight_sum_tail hk hL hδ hB ha d _ (lowerMinus_le_abs k d L δ B)⟩

end
end ConstrainedZeta.Hidden.Endpoint
