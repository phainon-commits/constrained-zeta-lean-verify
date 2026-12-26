import Std

namespace Recurrence

theorem absorb_difference_tail (a forcing mass small coefficient : Rat)
    (ha : 0 ≤ a) (hs : small ≤ 1/2)
    (hEstimate : a ≤ forcing+small*a+coefficient*mass) :
    a ≤ 2*(forcing+coefficient*mass) := by
  have h := Rat.mul_nonneg (show 0 ≤ 1/2-small by grind) ha
  grind [Rat.div_def]

theorem tail_max_step (mass next difference : Rat)
    (hMax : mass = max (next+difference) next) (hDiff : 0 ≤ difference) :
    mass ≤ next+difference := by
  have h : next ≤ next+difference := by grind
  rw [hMax, Rat.max_def]
  split <;> grind

theorem gronwall_step (mass next forcing kappa : Rat)
    (hMass : 0 ≤ mass) (hKappa : 0 ≤ kappa) (hHalf : kappa ≤ 1/2)
    (hEstimate : mass ≤ next+forcing+kappa*mass) :
    mass ≤ (1+2*kappa)*(next+forcing) := by
  have h₁ : (1-kappa)*mass ≤ next+forcing := by grind
  have h₂ := Rat.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+2*kappa by grind)
  have h₃ := Rat.mul_nonneg hKappa (show 0 ≤ 1-2*kappa by grind [Rat.div_def])
  have h₄ := Rat.mul_nonneg h₃ hMass
  grind

theorem spacing_cap (old cap budget ratio : Rat)
    (hRatio : 0 ≤ ratio) (hRatioOne : ratio ≤ 1) (hCap : 0 ≤ cap)
    (hOL : -cap ≤ old) (hOU : old ≤ cap)
    (hBL : -budget ≤ old) (hBU : old ≤ budget) :
    -cap ≤ ratio*old ∧ ratio*old ≤ cap ∧
    -(ratio*budget) ≤ ratio*old ∧ ratio*old ≤ ratio*budget := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hOL hRatio
  have h₂ := Rat.mul_le_mul_of_nonneg_left hOU hRatio
  have h₃ := Rat.mul_le_mul_of_nonneg_left hBL hRatio
  have h₄ := Rat.mul_le_mul_of_nonneg_left hBU hRatio
  have h₅ := Rat.mul_le_mul_of_nonneg_right hRatioOne hCap
  grind

theorem phase_margin (budget erosion oldExtra newLoss rest : Rat)
    (hE : 0 ≤ erosion) (hOld : 0 ≤ oldExtra)
    (hPay : oldExtra+newLoss+rest ≤ erosion*budget) :
    (1-erosion)*(budget+oldExtra)+rest ≤ budget-newLoss := by
  have h₁ := Rat.mul_nonneg hE hOld
  grind

theorem additive_band_balance (width zStart zEnd slope loss : Rat)
    (hNear : width-loss ≤ slope*(zEnd-zStart))
    (hSlope : 0 < slope) :
    (width-loss)/slope ≤ zEnd-zStart := by
  have hUnit : ((width-loss)/slope)*slope = width-loss :=
    Rat.div_mul_cancel (show slope ≠ 0 by grind)
  by_cases H : (width-loss)/slope ≤ zEnd-zStart
  · exact H
  · have ht : zEnd-zStart < (width-loss)/slope := by grind
    have hh := Rat.mul_lt_mul_of_pos_right ht hSlope
    grind

#print axioms absorb_difference_tail
#print axioms tail_max_step
#print axioms gronwall_step
#print axioms spacing_cap
#print axioms phase_margin
#print axioms additive_band_balance

end Recurrence
