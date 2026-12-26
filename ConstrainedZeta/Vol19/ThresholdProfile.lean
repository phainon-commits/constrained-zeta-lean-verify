import Std

namespace ThresholdProfile

def peakExponent (q : Rat) : Rat := 4*q/(q+1)

def goodLower (q b : Rat) : Rat := 1-q*(b-1)/(b*(q-1))
def goodUpper (q b : Rat) : Rat := 1-(b-1)/(q-1)
def thresholdNumerator (q w : Rat) : Rat := (q+1)*w-4

/-- K(11), for arbitrary nonzero coordinates instead of only q=5/2.
The conclusion is cross-multiplied by the common denominator. -/
theorem threshold_lower_cleared (q w b : Rat)
    (hb : b*(q-1) ≠ 0) (hscale : b*(q+1)*w = 4*q) :
    (4*(q-1))*goodLower q b = thresholdNumerator q w := by
  have hcancel : (q*(b-1)/(b*(q-1))) * (b*(q-1)) = q*(b-1) :=
    Rat.div_mul_cancel hb
  have hnonzero : b ≠ 0 := by
    intro h
    apply hb
    rw [h]
    grind
  have hd : (q*(b-1)/(b*(q-1))) * (4*(q-1)) = 4*q-(q+1)*w := by
    have hm : ((q*(b-1)/(b*(q-1))) * (4*(q-1))) * b =
        (4*q-(q+1)*w)*b := by
      calc
        _ = 4*((q*(b-1)/(b*(q-1)))*(b*(q-1))) := by grind
        _ = _ := by rw [hcancel]; grind
    grind
  unfold goodLower thresholdNumerator
  grind

theorem threshold_upper_cleared (q w b : Rat)
    (hq : q-1 ≠ 0) (hscale : b*(q+1)*w = 4*q) :
    ((q+1)*(q-1)*w)*goodUpper q b = q*thresholdNumerator q w := by
  have hcancel : ((b-1)/(q-1))*(q-1) = b-1 := Rat.div_mul_cancel hq
  unfold goodUpper thresholdNumerator
  calc
    _ = (q+1)*(q-1)*w - ((b-1)/(q-1)*(q-1))*(q+1)*w := by grind
    _ = _ := by rw [hcancel]; grind

theorem density_endpoint_order_factor (q w s : Rat) :
    s*(q*w-s)-w*(q*w-s) = (s-w)*(q*w-s) := by
  grind

theorem density_endpoint_order (q w s : Rat) (hws : w ≤ s) (hnum : 0 ≤ q*w-s) :
    w*(q*w-s) ≤ s*(q*w-s) :=
  Rat.mul_le_mul_of_nonneg_right hws hnum

/-- 1/2 and q/(q+1) at ω=2, stated with denominators cleared. -/
theorem threshold_at_two (q b : Rat)
    (hb : b*(q-1) ≠ 0) (hq : q-1 ≠ 0) (hscale : b*(q+1)*2 = 4*q) :
    4*(q-1)*goodLower q b = 2*(q-1) ∧
    ((q+1)*(q-1)*2)*goodUpper q b = 2*q*(q-1) := by
  constructor
  · rw [threshold_lower_cleared q 2 b hb hscale]
    grind [thresholdNumerator]
  · rw [threshold_upper_cleared q 2 b hq hscale]
    grind [thresholdNumerator]

theorem threshold_at_peak (q : Rat) :
    goodLower q 1 = 1 ∧ goodUpper q 1 = 1 := by
  simp only [goodLower, goodUpper]
  constructor <;> grind [Rat.div_def]

theorem square_example_interior (w : Rat) :
    thresholdNumerator (5/2) w = 7*w/2-4 ∧ 4*((5/2 : Rat)-1) = 6 := by
  simp only [thresholdNumerator]
  constructor <;> grind [Rat.div_def]

theorem log_switch_cancellation : 2 * (-3/4 : Rat) + 3/2 = 0 := by
  grind [Rat.div_def]

theorem rotated_quadrant_compare (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*x+y*y ≤ (x+y)*(x+y) := by
  have hxy := Rat.mul_nonneg hx hy
  grind

def alpha (beta : Rat) : Rat := (1 + 3*beta/2)/2

theorem root_cap_margin (beta : Rat) (hb : 1/3 ≤ beta) :
    1/4 ≤ alpha beta * beta := by
  have hx : 0 ≤ beta-1/3 := by grind [Rat.div_def]
  have hy : 0 ≤ 3*(beta+1)/4 := by grind [Rat.div_def]
  have heq : alpha beta*beta-1/4 = (beta-1/3)*(3*(beta+1)/4) := by
    grind [alpha, Rat.div_def]
  have h := Rat.mul_nonneg hx hy
  rw [← heq] at h
  grind [Rat.div_def]

theorem overlap_uniform_margin (beta : Rat)
    (hlo : 1/3 ≤ beta) (hhi : beta ≤ 2/3) :
    -3+2*beta+(8-2*beta)*(1-alpha beta) ≤ -1/2 := by
  have hx : 0 ≤ beta-1/3 := by grind [Rat.div_def]
  have hy : 0 ≤ 9/2-3*beta/2 := by grind [Rat.div_def]
  have heq : -1/2-(-3+2*beta+(8-2*beta)*(1-alpha beta)) =
      (beta-1/3)*(9/2-3*beta/2) := by
    grind [alpha, Rat.div_def]
  have h := Rat.mul_nonneg hx hy
  rw [← heq] at h
  grind [Rat.div_def]

theorem overlap_second_relative_exponent (beta y : Rat) :
    (-3+beta)+(8-beta)*y - ((-3+2*beta)+(8-2*beta)*y) = beta*(y-1) := by
  grind

theorem chebyshev_amplitude_bookkeeping (p k y : Rat) :
    (p*k^3)^2*(k^3*y)*y^2 = p^2*k^9*y^3 := by
  grind

theorem small_y_interference_cancel (k : Nat) (y : Rat) :
    y^(k+6) = y^(k+3)*y^3 := by
  have h : k+6 = (k+3)+3 := by omega
  rw [h]; exact Lean.Grind.Semiring.pow_add y (k+3) 3

theorem overlap_fit_euler_degrees (p y : Rat) :
    (18 : Rat)/3 - 5 = 1 ∧ p^2*y^5 = y^2*(p^2*y^3) := by
  constructor <;> grind [Rat.div_def]

theorem root_cap_degree_margin (beta : Rat) (hb : 1/3 ≤ beta) :
    4/25 ≤ alpha beta * beta - 9/100 := by
  have h := root_cap_margin beta hb
  grind [Rat.div_def]

theorem threshold_realizes_scale (q w : Rat) (hq : q+1 ≠ 0) (hw : w ≠ 0) :
    (peakExponent q/w)*(q+1)*w = 4*q := by
  calc
    _ = ((peakExponent q/w)*w)*(q+1) := by grind
    _ = peakExponent q*(q+1) := by rw [Rat.div_mul_cancel hw]
    _ = 4*q := Rat.div_mul_cancel hq

#print axioms threshold_lower_cleared
#print axioms threshold_upper_cleared
#print axioms density_endpoint_order_factor
#print axioms density_endpoint_order
#print axioms threshold_at_two
#print axioms threshold_at_peak
#print axioms square_example_interior
#print axioms log_switch_cancellation
#print axioms rotated_quadrant_compare
#print axioms root_cap_margin
#print axioms overlap_uniform_margin
#print axioms overlap_second_relative_exponent
#print axioms chebyshev_amplitude_bookkeeping
#print axioms small_y_interference_cancel
#print axioms overlap_fit_euler_degrees

#print axioms root_cap_degree_margin
#print axioms threshold_realizes_scale

end ThresholdProfile


