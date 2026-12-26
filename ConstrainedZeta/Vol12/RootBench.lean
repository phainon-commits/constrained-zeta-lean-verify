import ConstrainedZeta.Common.InlineNat

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

namespace RootBench

def denominator : Nat := 10^80
def offset : Nat := denominator * 10000

/-- Homogeneous Horner numerator for coefficients in ascending order.
    At `x / denominator`, this is `denominator^6` times the polynomial. -/
def numerator (x c0 c1 c2 c3 c4 c5 c6 : Nat) : Nat :=
  let d := denominator
  let h5 := c6*x + c5*d
  let h4 := h5*x + c4*d^2
  let h3 := h4*x + c3*d^3
  let h2 := h3*x + c2*d^4
  let h1 := h2*x + c1*d^5
  h1*x + c0*d^6

/-- The corresponding numerator with seven equal offset coefficients. -/
def offsetNumerator (x : Nat) : Nat :=
  offset * numerator x 1 1 1 1 1 1 1

/-- Row layout is L, R, followed by seven lower/upper coefficient pairs. -/
abbrev Check := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
  Nat → Nat → Nat → Nat → Bool

/-- Check ordered endpoints, ordered coefficient intervals, and strict signs.
    The actual coefficient for an encoded integer `c` is `(c-offset)/denominator`.
    Comparing to `offsetNumerator` avoids subtracting offsets in `Nat`. -/
def check : Check := fun l r a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 =>
  Nat.ble 1 l && Nat.ble (l+1) r &&
  Nat.ble a0 b0 && Nat.ble a1 b1 && Nat.ble a2 b2 && Nat.ble a3 b3 &&
  Nat.ble a4 b4 && Nat.ble a5 b5 && Nat.ble a6 b6 &&
  Nat.ble (numerator l b0 b1 b2 b3 b4 b5 b6 + 1) (offsetNumerator l) &&
  Nat.ble (offsetNumerator r + 1) (numerator r a0 a1 a2 a3 a4 a5 a6)

noncomputable def quick : Check := inline_nat [denominator, offset] check

theorem quick_eq : quick = check := by inline_nat_rfl

#print axioms quick_eq

end RootBench
