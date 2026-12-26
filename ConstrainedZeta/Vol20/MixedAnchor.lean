import Std

namespace MixedAnchor

/-- At a positive weighted peak, a leftward weight slope stronger
than the forward increment rules out a maximum on the right. -/
theorem forward_step_excludes_right_peak
    (leftWeight rightWeight leftValue rightValue step slope : Rat)
    (hRightWeight : 0 < rightWeight) (hLeftValue : 0 ≤ leftValue)
    (hSlope : rightWeight * (1 + step*slope) ≤ leftWeight)
    (hMove : rightValue < (1 + step*slope)*leftValue) :
    rightWeight*rightValue < leftWeight*leftValue := by
  have h₁ := Rat.mul_lt_mul_of_pos_left hMove hRightWeight
  have h₂ := Rat.mul_le_mul_of_nonneg_right hSlope hLeftValue
  grind

/-- Reverse comparison in a margin form. The product term is
retained, leaving the quadratic remainder for the analytic step. -/
theorem reverse_margin_product (step a slope margin : Rat)
    (hstep : 0 < step) (hmargin : 0 < margin)
    (hFirst : margin ≤ a+slope) (hSecond : -(step*margin/2) ≤ step*step*a*slope) :
    1 < (1+step*a)*(1+step*slope) := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hFirst (by grind : 0 ≤ step)
  have hp := Rat.mul_pos hstep hmargin
  have hidentity : (1+step*a)*(1+step*slope) =
      1+step*(a+slope)+step*step*a*slope := by grind
  rw [hidentity]
  grind [Rat.div_def]

theorem reverse_step_excludes_left_peak
    (leftWeight rightWeight leftValue rightValue step a slope : Rat)
    (hWeight : 0 < leftWeight) (hw : 0 < rightWeight) (hValue : 0 < leftValue)
    (hOne : 0 ≤ 1+step*a)
    (hWeightStep : leftWeight*(1+step*slope) ≤ rightWeight)
    (hValueStep : (1+step*a)*leftValue ≤ rightValue)
    (hProduct : 1 < (1+step*a)*(1+step*slope)) :
    leftWeight*leftValue < rightWeight*rightValue := by
  have hscaled : 0 ≤ (1+step*a)*leftValue := Rat.mul_nonneg hOne (by grind)
  have h₁ := Rat.mul_le_mul_of_nonneg_right hWeightStep hscaled
  have h₂ := Rat.mul_le_mul_of_nonneg_left hValueStep (by grind : 0 ≤ rightWeight)
  have hp := Rat.mul_lt_mul_of_pos_left hProduct (Rat.mul_pos hWeight hValue)
  grind

/-- A small anchor and a small corrected one-step move exclude
both signs of a neighboring maximum of size at least M/2. -/
theorem anchor_neighbor_small (mass anchor value : Rat)
    (hM : 0 < mass)
    (hAnchorLo : -(mass/8) ≤ anchor) (hAnchorHi : anchor ≤ mass/8)
    (hMoveLo : -(mass/8) ≤ value-anchor) (hMoveHi : value-anchor ≤ mass/8) :
    -(mass/2) < value ∧ value < mass/2 := by
  constructor <;> grind [Rat.div_def]

/-- Adding a nondecreasing damping term can only improve a
previously valid long-memory inequality for log weight ratios. -/
theorem extra_damping_preserves_memory (baseGrowth guard extra : Rat)
    (hMemory : baseGrowth ≤ guard) (hExtra : 0 ≤ extra) :
    baseGrowth-guard-extra ≤ 0 := by
  grind

theorem early_reset_stays_left (t resetFloor resetWindow : Rat)
    (h₁ : 16*resetFloor ≤ t) (h₂ : 16*resetWindow ≤ t) :
    16*max resetFloor resetWindow ≤ t := by
  by_cases h : resetFloor ≤ resetWindow
  · rw [Rat.max_def, if_pos h]
    exact h₂
  · have h' : resetWindow ≤ resetFloor := by grind
    rw [Rat.max_def, if_neg h]
    exact h₁

theorem normalized_anchor_cancel (a b : Rat) (h : a+b ≠ 0) :
    b/(a+b)*a-a/(a+b)*b = 0 ∧ b/(a+b)+a/(a+b) = 1 := by
  have ha : (a/(a+b))*(a+b) = a := Rat.div_mul_cancel h
  have hb : (b/(a+b))*(a+b) = b := Rat.div_mul_cancel h
  constructor <;> grind

#print axioms forward_step_excludes_right_peak
#print axioms reverse_margin_product
#print axioms reverse_step_excludes_left_peak
#print axioms anchor_neighbor_small
#print axioms extra_damping_preserves_memory
#print axioms early_reset_stays_left
#print axioms normalized_anchor_cancel

end MixedAnchor

