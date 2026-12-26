import Std

/- Finite rational algebra for the spectral split in Volume XV, K.
   Analytic integral, exponential, and norm estimates enter as hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SpectralSplit

def sum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sum f n + f n

theorem sumMonotone (f g : Nat → Rat) (n : Nat)
    (pointwise : ∀ j < n, f j ≤ g j) : sum f n ≤ sum g n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have previous := ih (fun j hj => pointwise j (Nat.lt_succ_of_lt hj))
    have last := pointwise n (Nat.lt_succ_self n)
    simp only [sum]
    grind

theorem sumScale (f : Nat → Rat) (n : Nat) (scale : Rat) :
    sum (fun j => scale * f j) n = scale * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; grind

theorem squareStrict (x y : Rat) (hx : 0 ≤ x) (hxy : x < y) : x ^ 2 < y ^ 2 := by
  have hy : 0 < y := by grind
  have first := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hxy) hx
  have second := Rat.mul_lt_mul_of_pos_right hxy hy
  grind

theorem squareReflect (x y : Rat) (hy : 0 ≤ y) (hs : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  apply Rat.not_lt.mp
  intro reverse
  exact (Rat.not_lt.mpr hs) (squareStrict y x hy reverse)

theorem prefixStep (left leftNext right rightNext penalty penaltyNext : Rat)
    (leftBound : leftNext ≤ left)
    (rightGrowth : rightNext - right < penaltyNext - penalty) :
    leftNext + rightNext - penaltyNext < left + right - penalty := by
  grind

theorem decreasingPrefix (f : Nat → Rat)
    (step : ∀ j, f (j + 1) ≤ f j) (i j : Nat) (order : i ≤ j)
    (ending : 0 ≤ f j) : 0 ≤ f i := by
  induction j with
  | zero =>
    have first : i = 0 := by omega
    simpa [first] using ending
  | succ j ih =>
    by_cases last : i = j + 1
    · simpa [last] using ending
    · exact ih (by omega) (Rat.le_trans ending (step j))

theorem tiltedLeftStep (delta base current next : Rat)
    (deltaNonnegative : 0 ≤ delta) (deltaSmall : 1048576 * delta ≤ 1)
    (basePositive : 0 < base) (currentNonnegative : 0 ≤ current)
    (recurrence : next * base = current * (base - delta)) :
    (1 - 512 * delta) * next ≤ (1 - 512 * delta) * current := by
  have weightedDelta := Rat.mul_nonneg currentNonnegative deltaNonnegative
  have weightNonnegative : 0 ≤ 1 - 512 * delta := by grind
  have afterMultiplying : next * base ≤ current * base := by grind
  have step := Rat.le_of_mul_le_mul_right afterMultiplying basePositive
  exact Rat.mul_le_mul_of_nonneg_left step weightNonnegative

theorem finiteMomentLoss (loss moment : Nat → Rat) (n : Nat)
    (pointwise : ∀ j < n, 524288 * moment j ≤ loss j) :
    524288 * sum moment n ≤ sum loss n := by
  rw [← sumScale]
  exact sumMonotone _ _ _ pointwise

theorem largeMassMoment (near far total y inverseH moment : Rat)
    (positiveH : 0 ≤ inverseH) (split : total = near + far)
    (largeMass : y ≤ 2 * total) (nearSmall : 4 * near ≤ y)
    (farMoment : inverseH * far ≤ moment) :
    y * inverseH ≤ 4 * moment := by
  have farLarge : y ≤ 4 * far := by grind
  have scaled := Rat.mul_le_mul_of_nonneg_right farLarge positiveH
  have momentScaled := Rat.mul_le_mul_of_nonneg_left farMoment (by decide +kernel : (0 : Rat) ≤ 4)
  grind

theorem largeMassOuterNegative
    (pIn pOut momentIn momentOut yOverH loss gain : Rat)
    (momentNonnegative : 0 ≤ momentIn)
    (largeMoment : yOverH ≤ 4 * momentIn)
    (rearInner : pIn ≤ 512 * (momentIn + yOverH))
    (momentDecreases : momentOut ≤ momentIn)
    (leftLoss : 524288 * momentIn ≤ loss)
    (rightGain : gain ≤ 131072 * momentIn)
    (shift : pOut ≤ pIn - loss + gain) :
    pOut ≤ -512 * (momentOut + yOverH) := by
  grind

theorem smallMassOuterNegative (leftMass rightMass y moment yOverH : Rat)
    (leftSmall : 2 * leftMass ≤ y)
    (rightSmall : 4 * rightMass ≤ y)
    (momentSmall : 1048576 * moment ≤ leftMass)
    (largeH : 2097152 * yOverH ≤ y)
    (yNonnegative : 0 ≤ y) :
    leftMass + rightMass - y ≤ -512 * (moment + yOverH) := by
  grind

theorem monotonePower (base : Rat) (baseLarge : 1 ≤ base)
    (i j : Nat) (order : i ≤ j) : base ^ i ≤ base ^ j := by
  have baseNonnegative : 0 ≤ base := by grind
  induction j with
  | zero =>
    have first : i = 0 := by omega
    rw [first]
    exact Rat.le_refl
  | succ j ih =>
    by_cases last : i = j + 1
    · rw [last]
      exact Rat.le_refl
    · have first := ih (by omega)
      have second : base ^ j ≤ base ^ (j + 1) := by
        simpa only [Rat.pow_succ, Rat.mul_one] using
          Rat.mul_le_mul_of_nonneg_left baseLarge (Rat.pow_nonneg (n := j) baseNonnegative)
      exact Rat.le_trans first second

theorem separatedColumnScales (radius attenuation : Rat) (front cut rear : Nat)
    (radiusLarge : 1 ≤ radius) (attenuationNonnegative : 0 ≤ attenuation)
    (compensation : 1 ≤ attenuation * radius)
    (frontOrder : front ≤ cut) (rearOrder : cut + 1 ≤ rear) :
    radius ^ front ≤ attenuation * radius ^ rear := by
  have nonnegative : 0 ≤ radius := by grind
  have frontBound := monotonePower radius radiusLarge front cut frontOrder
  have rearBound := monotonePower radius radiusLarge (cut + 1) rear rearOrder
  have middle := Rat.mul_le_mul_of_nonneg_right compensation (Rat.pow_nonneg (n := cut) nonnegative)
  have middle' : radius ^ cut ≤ attenuation * radius ^ (cut + 1) := by
    rw [Rat.pow_succ]
    grind
  exact Rat.le_trans frontBound
    (Rat.le_trans middle' (Rat.mul_le_mul_of_nonneg_left rearBound attenuationNonnegative))

theorem moveEnergy (frontIn frontOut rearIn rearOut : Nat → Rat) (headCount rearCount : Nat)
    (front : ∀ j < headCount, frontIn j ≤ frontOut j)
    (rear : ∀ j < rearCount, rearIn j ≤ rearOut j) :
    sum frontIn headCount + sum rearIn rearCount ≤
      sum frontOut headCount + sum rearOut rearCount := by
  have frontEnergy := sumMonotone _ _ _ front
  have rearEnergy := sumMonotone _ _ _ rear
  grind

theorem transferEnergy
    (frontIn frontOut rearIn rearOut : Nat → Rat) (headCount rearCount : Nat)
    (frontScale rearScale : Rat)
    (frontNonnegative : ∀ j < headCount, 0 ≤ frontIn j)
    (scales : frontScale ≤ rearScale) (rearScaleNonnegative : 0 ≤ rearScale)
    (frontColumns : ∀ j < headCount, frontOut j ≤ frontScale * frontIn j)
    (rearColumns : ∀ j < rearCount, rearScale * rearIn j ≤ rearOut j)
    (rearDominance : 3 * sum frontIn headCount ≤ sum rearIn rearCount) :
    3 * sum frontOut headCount ≤ sum rearOut rearCount := by
  have first := sumMonotone frontOut (fun j => frontScale * frontIn j) headCount frontColumns
  have second := sumMonotone
    (fun j => frontScale * frontIn j) (fun j => rearScale * frontIn j) headCount
    (fun j hj => Rat.mul_le_mul_of_nonneg_right scales (frontNonnegative j hj))
  have fourth := sumMonotone (fun j => rearScale * rearIn j) rearOut rearCount rearColumns
  rw [sumScale] at first
  simp only [sumScale] at second fourth
  have third := Rat.mul_le_mul_of_nonneg_left rearDominance rearScaleNonnegative
  have frontUpper := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans first second) (by decide +kernel : (0 : Rat) ≤ 3)
  grind

theorem dominantSegmentNorm (piece energyNorm observedNorm : Rat)
    (observedNonnegative : 0 ≤ observedNorm)
    (quarter : energyNorm ^ 2 ≤ 4 * piece)
    (largeColumns : 512 ^ 2 * piece ≤ observedNorm ^ 2) :
    256 * energyNorm ≤ observedNorm := by
  apply squareReflect _ _ observedNonnegative
  have scale := Rat.mul_le_mul_of_nonneg_left quarter
    (by decide +kernel : (0 : Rat) ≤ 65536)
  grind

theorem absorbSelectedSphere
    (innerY innerZ chosenY chosenZ innerH chosenH bound tail : Rat)
    (innerError : innerY ≤ innerH + 24 * innerZ + tail)
    (chosenError : chosenY ≤ chosenH + 24 * chosenZ + tail)
    (selected : 256 * chosenZ ≤ chosenY) (energyMoves : innerZ ≤ chosenZ)
    (innerNonnegative : 0 ≤ innerZ) (innerBound : innerH ≤ bound)
    (chosenBound : chosenH ≤ bound) :
    innerY + innerZ ≤ 2 * (bound + tail) := by
  grind

theorem selectAndAbsorb
    (frontIn rearIn frontOut rearOut innerY innerZ outerY outerZ innerH outerH bound tail : Rat)
    (innerSum : innerZ ^ 2 = frontIn + rearIn)
    (outerSum : outerZ ^ 2 = frontOut + rearOut)
    (rearNonnegative : 0 ≤ rearOut)
    (transfer : 3 * frontIn ≤ rearIn → 3 * frontOut ≤ rearOut)
    (frontLarge : 512 ^ 2 * frontIn ≤ innerY ^ 2)
    (rearLarge : 512 ^ 2 * rearOut ≤ outerY ^ 2)
    (innerYNonnegative : 0 ≤ innerY) (outerYNonnegative : 0 ≤ outerY)
    (innerZNonnegative : 0 ≤ innerZ) (outerZNonnegative : 0 ≤ outerZ)
    (energyMoves : innerZ ^ 2 ≤ outerZ ^ 2)
    (innerError : innerY ≤ innerH + 24 * innerZ + tail)
    (outerError : outerY ≤ outerH + 24 * outerZ + tail)
    (innerBound : innerH ≤ bound) (outerBound : outerH ≤ bound) :
    innerY + innerZ ≤ 2 * (bound + tail) := by
  by_cases innerWins : innerZ ^ 2 ≤ 4 * frontIn
  · have selected := dominantSegmentNorm _ _ _ innerYNonnegative innerWins frontLarge
    exact absorbSelectedSphere _ _ _ _ _ _ _ _ innerError innerError selected
      Rat.le_refl innerZNonnegative innerBound innerBound
  · have rearInner : 3 * frontIn ≤ rearIn := by grind
    have rearOuter := transfer rearInner
    have outerWins : outerZ ^ 2 ≤ 4 * rearOut := by grind
    have selected := dominantSegmentNorm _ _ _ outerYNonnegative outerWins rearLarge
    exact absorbSelectedSphere _ _ _ _ _ _ _ _ innerError outerError selected
      (squareReflect _ _ outerZNonnegative energyMoves) innerZNonnegative innerBound outerBound

theorem missingMomentCounterexample :
    ((511 : Rat) ≤ 512 * (0 + 1)) ∧
    ((0 : Rat) ≤ 0) ∧
    ((131072 * 0 : Rat) ≥ 0) ∧
    ((511 : Rat) ≤ 511 - 0 + 0) ∧
    ¬ ((511 : Rat) ≤ -512 * (0 + 1)) := by decide +kernel

theorem reversedEnergyCounterexample :
    ((3 * (1 / 10) : Rat) ≤ 1) ∧
    ((16 : Rat) = 160 * (1 / 10)) ∧
    ((1 : Rat) = 1 * 1) ∧
    ¬ ((3 * 16 : Rat) ≤ 1) := by decide +kernel

theorem insufficientAbsorptionCounterexample :
    ((256 : Rat) ≤ 256 * 1) ∧
    ((256 : Rat) ≤ 0 + 256 * 1 + 0) ∧
    ¬ ((256 + 1 : Rat) ≤ 2 * (0 + 0)) := by decide +kernel

#print axioms sumMonotone
#print axioms sumScale
#print axioms squareStrict
#print axioms squareReflect
#print axioms prefixStep
#print axioms decreasingPrefix
#print axioms tiltedLeftStep
#print axioms finiteMomentLoss
#print axioms largeMassMoment
#print axioms largeMassOuterNegative
#print axioms smallMassOuterNegative
#print axioms monotonePower
#print axioms separatedColumnScales
#print axioms moveEnergy
#print axioms transferEnergy
#print axioms dominantSegmentNorm
#print axioms absorbSelectedSphere
#print axioms selectAndAbsorb
#print axioms missingMomentCounterexample
#print axioms reversedEnergyCounterexample
#print axioms insufficientAbsorptionCounterexample

end SpectralSplit
