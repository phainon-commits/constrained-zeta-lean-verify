import Std
/- Algebraic identities for the second frequency correction in I and J.
   All variables in the ring identities are independent rational numbers.
   The analytic reduction to these identities belongs to the manuscript. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace MovingOffset

theorem shiftThree (m u : Rat) :
    1 - (m+3)*(1-(m+2)*(1-(m+1)*u)) =
      (m+2)^2 - (m+1)*(m+2)*(m+3)*u := by
  grind

theorem shiftBackThree (m x : Rat) :
    m*(m-1)*(m-2)*x =
    (m-1)^2 - (1-m*(1-(m-1)*(1-(m-2)*x))) := by
  grind

theorem coefficient (s a v c : Rat) :
    (s+c-2)*a+(2-s)*c*s-(s-v)^3 =
    (s+c-2)*(a-s^2)+(3*v-2)*s^2+(2*c-3*v^2)*s+v^3 := by
  grind

theorem dividedProduct (x y f g : Rat) :
    2*(y*g-x*f) = (g+f)*(y-x)+(x+y)*(g-f) := by
  grind

theorem eliminateJet (dw h d v : Rat) :
    (dw + h*(d+6*v-4))-3*h*(d+2*v) = dw-2*h*d-4*h := by
  grind

theorem convexPolynomial (a u : Rat) :
    (a+u)*(1+u)-2*a*(1-a)^2 =
    (u-a*(1-a))+u*(a+u)+a^2*(3-2*a) := by
  grind

theorem separation (h d dw : Rat) (hp : 0 < h) (bp : -1 < d) (bw : dw < h) :
    dw-2*h*d-4*h < -h := by
  have pos : 0 < h*(d+1) := by
    exact Rat.mul_pos hp (by grind)
  grind

end MovingOffset

#print axioms MovingOffset.shiftThree
#print axioms MovingOffset.shiftBackThree
#print axioms MovingOffset.coefficient
#print axioms MovingOffset.dividedProduct
#print axioms MovingOffset.eliminateJet
#print axioms MovingOffset.convexPolynomial
#print axioms MovingOffset.separation
