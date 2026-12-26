import Std

/- Finite algebra for G3. Real analysis and the sampled width equation are separate. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace VariablePowerScales

theorem balance (beta kappa : Rat)
    (eqn : kappa * (2 + 3 * beta) = 4 * beta) :
    kappa = beta * (2 - 3 * kappa / 2) := by
  grind

theorem upperExponentGaps (beta kappa sigma : Rat)
    (eqn : kappa * (2 + 3 * beta) = 4 * beta)
    (scale : sigma = 2 + 3 * kappa / 2) :
    (3 - sigma) * (2 + 3 * beta) = 2 - 3 * beta ∧
    (sigma - (1 + 3 * beta)) * (2 + 3 * beta) =
      (2 - 3 * beta) * (1 + 3 * beta) := by
  constructor <;> grind

theorem halfPower (kappa sigma decay : Rat)
    (eqn : kappa * (2 + 3 * (1 / 2 : Rat)) = 4 * (1 / 2 : Rat))
    (scale : sigma = 2 + 3 * kappa / 2)
    (movement : decay = 5 * kappa / 2 - 2) :
    kappa = 4 / 7 ∧ sigma = 20 / 7 ∧ decay = -4 / 7 := by
  grind

theorem uniformlySmallMovement (kappa : Rat) (cap : kappa ≤ 2 / 3) :
    5 * kappa / 2 - 2 ≤ -1 / 3 := by
  grind

theorem samplingWindow (ak a s row endpoint cutoff : Rat)
    (hak : 0 ≤ ak) (separated : 4 * ak ≤ a) (hcenter : a ≤ s)
    (left : s / 2 ≤ row) (right : row ≤ 7 * endpoint / 8)
    (endWithin : endpoint ≤ cutoff) :
    ak ≤ row ∧ row ≤ cutoff := by
  grind

theorem criticalScales (n qRoot R a rho : Rat)
    (positive : 0 < qRoot)
    (reflect : R * n ^ 2 = qRoot)
    (early : a = R * qRoot ^ 2)
    (endpoint : rho * qRoot ^ 4 = R) :
    a * n ^ 2 = qRoot ^ 3 ∧ rho * (n ^ 2 * qRoot ^ 3) = 1 := by
  constructor
  · grind
  · have eqn : (rho * (n ^ 2 * qRoot ^ 3)) * qRoot = 1 * qRoot := by grind
    apply Rat.le_antisymm
    · exact Rat.le_of_mul_le_mul_right (by rw [eqn]; exact Rat.le_refl) positive
    · exact Rat.le_of_mul_le_mul_right (by rw [eqn]; exact Rat.le_refl) positive

theorem removeHalfHeight (Q k C slack : Rat)
    (height : Q ≤ Q / 2 + C * k + slack) :
    Q ≤ 2 * C * k + 2 * slack := by
  grind

theorem claimedPowerFiveHalvesFailsG3Balance :
    (1 / 3 : Rat) < (1 / 2) * (2 - 3 * (1 / 3) / 2) := by
  decide +kernel

theorem plateauSlopeDoesNotImplyLogConvexity :
    let w : Rat → Rat := fun y => 4 * y - y ^ 2
    let dw : Rat → Rat := fun y => 4 * y - 2 * y ^ 2
    0 < w 1 ∧ 0 < w (3 / 2) ∧ 0 < dw 1 ∧ 0 < dw (3 / 2) ∧
    dw (3 / 2) / w (3 / 2) < dw 1 / w 1 := by
  decide +kernel

#print axioms balance
#print axioms upperExponentGaps
#print axioms halfPower
#print axioms uniformlySmallMovement
#print axioms samplingWindow
#print axioms criticalScales
#print axioms removeHalfHeight
#print axioms claimedPowerFiveHalvesFailsG3Balance
#print axioms plateauSlopeDoesNotImplyLogConvexity

end VariablePowerScales
