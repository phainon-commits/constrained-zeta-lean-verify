import Std

/- Finite algebra behind the lower-bound construction. The variables in the first
   identity describe u = v + w with w nonnegative on the analytic kernel support. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LowerBoundInterfaces

theorem kernelShift (v w : Rat) (j m : Nat) :
    ((m : Rat) + 1) * (v + w) * (v ^ j * w ^ m) - 2 * (v ^ j * w ^ (m + 1)) =
    ((m : Rat) - 1) * (v ^ j * w ^ (m + 1)) +
      ((m : Rat) + 1) * (v ^ (j + 1) * w ^ m) := by
  simp only [Rat.pow_succ]
  grind

theorem kernelStepLowerBound (b i j term nextTerm : Rat)
    (hj : j ≤ i) (hb : i + 2 ≤ b) (ht : 0 ≤ term) (hn : 0 ≤ nextTerm) :
    0 ≤ (b - i - 2) * term ∧
    (b - i - 2) * term ≤ (b - j - 2) * term + (b - j) * nextTerm := by
  have lo : 0 ≤ b - i - 2 := by grind
  have hi : b - i - 2 ≤ b - j - 2 := by grind
  have addend := Rat.mul_nonneg (by grind : 0 ≤ b - j) hn
  exact ⟨Rat.mul_nonneg lo ht, Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi ht) (by grind)⟩

theorem combineSlopes (lower upper d1 d2 v1 v2 : Rat)
    (positive : 0 < v1 + v2)
    (hl1 : lower * v1 ≤ d1) (hl2 : lower * v2 ≤ d2)
    (hu1 : d1 ≤ upper * v1) (hu2 : d2 ≤ upper * v2) :
    lower ≤ (d1 + d2) / (v1 + v2) ∧ (d1 + d2) / (v1 + v2) ≤ upper := by
  have cancel := Rat.div_mul_cancel (a := d1 + d2) (Rat.ne_of_gt positive)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ positive <;> grind

theorem preserveRelativeSlope (u1 u2 w1 w2 : Rat)
    (hu1 : 0 < u1) (hu2 : 0 ≤ u2)
    (lowerW : 3 / 4 * u1 ≤ w1) (upperW : w1 ≤ 5 / 4 * u1)
    (lowerDW : 3 / 4 * u2 ≤ w2) (upperDW : w2 ≤ 5 / 4 * u2) :
    0 < w1 ∧ w1 * u2 / 2 ≤ w2 * u1 ∧ w2 * u1 ≤ 2 * (w1 * u2) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right lowerW hu2
  have h2 := Rat.mul_le_mul_of_nonneg_right upperW hu2
  have h3 := Rat.mul_le_mul_of_nonneg_right lowerDW (Rat.le_of_lt hu1)
  have h4 := Rat.mul_le_mul_of_nonneg_right upperDW (Rat.le_of_lt hu1)
  grind

theorem oppositeEndpointSigns
    (principal small large nearW nearDW farW farDW nearR farR xNear xFar : Rat)
    (hp : 0 < principal) (hxn : xNear < 0) (hxf : xFar < 0)
    (hs0 : 0 ≤ small) (hs : small ≤ principal / 4) (hl : 4 * principal ≤ large)
    (hnw : nearW ≤ 1 / 10) (hnd : -(1 / 10) ≤ nearDW)
    (hfw : -(1 / 10) ≤ farW) (hfd : farDW ≤ 1 / 10)
    (hnr : -(principal / 4) ≤ nearR) (hfr : farR ≤ principal / 4) :
    xNear * (principal * (1 + nearDW) - small * (1 + nearW) + nearR) < 0 ∧
      0 < xFar * (principal * (1 + farDW) - large * (1 + farW) + farR) := by
  have nearWBound := Rat.mul_le_mul_of_nonneg_left hnw hs0
  have nearDWBound := Rat.mul_le_mul_of_nonneg_left hnd (Rat.le_of_lt hp)
  have nearTerm := Rat.mul_le_mul_of_nonneg_right hs (by grind : 0 ≤ (11 / 10 : Rat))
  have hLarge : 0 ≤ large := by grind
  have farWBound := Rat.mul_le_mul_of_nonneg_left hfw hLarge
  have farDWBound := Rat.mul_le_mul_of_nonneg_left hfd (Rat.le_of_lt hp)
  have farTerm := Rat.mul_le_mul_of_nonneg_right hl (by grind : 0 ≤ (9 / 10 : Rat))
  have near : 0 < principal * (1 + nearDW) - small * (1 + nearW) + nearR := by grind
  have far : 0 < -(principal * (1 + farDW) - large * (1 + farW) + farR) := by grind
  have nearSigned := Rat.mul_pos (by grind : 0 < -xNear) near
  have farSigned := Rat.mul_pos (by grind : 0 < -xFar) far
  grind

theorem dilationIntegralMonomial (s c inverseDegree : Rat) (m : Nat) :
    c * ((2 : Rat) ^ m - 1) * s ^ (m + 1) * inverseDegree =
      c * s * ((2 * s) ^ m - s ^ m) * inverseDegree := by
  have expand : (2 * s) ^ m = (2 : Rat) ^ m * s ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Rat.pow_succ, ih]
      grind
  rw [expand, Rat.pow_succ]
  grind

def triangularRow (weight source : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => triangularRow weight source n + weight n * source n

theorem preserveTriangularHead (w v p q : Nat → Rat) (n : Nat)
    (columns : ∀ j, j < n → p j = q j) (weights : ∀ j, j < n → w j = v j) :
    triangularRow w p n = triangularRow v q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prevColumns : ∀ j, j < n → p j = q j :=
      fun j h => columns j (Nat.lt_succ_of_lt h)
    have prevWeights : ∀ j, j < n → w j = v j :=
      fun j h => weights j (Nat.lt_succ_of_lt h)
    simp only [triangularRow, ih prevColumns prevWeights, columns n (Nat.lt_succ_self n),
      weights n (Nat.lt_succ_self n)]

theorem cubicWindowPreservesBudget (t L a measured C : Rat)
    (ht : 0 < t) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (weighted : t ^ 2 * measured ≤ C * (L * t) ^ 3)
    (smallWindow : L * t ≤ a) :
    measured ≤ C * L ^ 2 * a := by
  have square : 0 < t ^ 2 := by
    have prod := Rat.mul_pos ht ht
    grind
  have weight : 0 ≤ C * L ^ 2 := by
    have sq := Rat.mul_nonneg hL hL
    exact Rat.mul_nonneg hC (by grind)
  have bound := Rat.mul_le_mul_of_nonneg_left smallWindow weight
  apply Rat.le_of_mul_le_mul_right _ square
  calc
    measured * t ^ 2 = t ^ 2 * measured := Rat.mul_comm _ _
    _ ≤ C * (L * t) ^ 3 := weighted
    _ = C * L ^ 2 * (L * t) * t ^ 2 := by grind
    _ ≤ C * L ^ 2 * a * t ^ 2 := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt square)

#print axioms kernelShift
#print axioms kernelStepLowerBound
#print axioms combineSlopes
#print axioms preserveRelativeSlope
#print axioms oppositeEndpointSigns
#print axioms dilationIntegralMonomial
#print axioms preserveTriangularHead
#print axioms cubicWindowPreservesBudget

end LowerBoundInterfaces
