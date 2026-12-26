import ConstrainedZeta.Vol03.MomentGapAndIdentifiability
import ConstrainedZeta.Vol09.Elimination

open ConstrainedZeta.Vol03.MomentGapAndIdentifiability

-- The conditional quotient equality cannot be mistaken for an unconditional identity.
example : r2Cubic (1 / 2 : Rat) = 5 / 24 := by
  unfold r2Cubic
  grind [Rat.div_def]

example : r2Numerator (1 / 2 : Rat) / r2Denominator (1 / 2 : Rat) ≠ 2 * (1 / 2 : Rat) - 1 := by
  unfold r2Numerator r2Denominator
  grind [Rat.div_def]

-- The replacement applies even at a known non-root.
example : r2Numerator (1 / 2 : Rat) -
    (2 * (1 / 2 : Rat) - 1) * r2Denominator (1 / 2 : Rat) = 5 / 24 := by
  rw [r2_all_remainder_identity]
  unfold r2Cubic
  grind [Rat.div_def]

namespace ConstrainedZeta.Vol09.Rank
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

-- The old range check would accept this forged, nonzero residue.
example : verify period3 23 5 144 1 hints3_23 = false := by decide +kernel
-- The same authentic tape must not certify a different period matrix.
example : verify period5 23 5 144 52521 hints3_23 = false := by decide +kernel
-- Dropping a row or moving the first pivot invalidates the witness.
example : verify period3 23 5 144 52521 hints3_23.tail = false := by decide +kernel
example : verify period3 23 5 144 52521 (0 :: hints3_23.tail) = false := by decide +kernel
-- Two equal input rows cannot have two distinct leading columns.
example : sweep 1 [1, 1] [] 0 1 [0, 0] = 0 := by decide +kernel
example : sweep 1 [1, basis 1] [] 0 1 [0, 1] = 1 := by decide +kernel
end ConstrainedZeta.Vol09.Rank
