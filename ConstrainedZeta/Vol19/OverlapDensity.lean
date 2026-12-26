import Std

namespace OverlapDensity

def sigma (beta : Rat) : Rat := 2 + 3 * beta / (1 + 3 * beta / 2)
def nExponent (beta : Rat) : Rat := (1 + 3 * beta / 2) / 2

def squareSigma : Rat := sigma (1/2)
def squareQ : Rat := squareSigma * nExponent (1/2)
def squareEnd : Rat := squareSigma / 2

theorem square_parameters :
    squareSigma = 20/7 ∧ nExponent (1/2) = 7/8 ∧
    squareQ = 5/2 ∧ squareEnd = 10/7 := by
  simp only [squareSigma, sigma, nExponent, squareQ, squareEnd]
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

theorem square_windows :
    squareSigma - squareQ = 5/14 ∧
    squareEnd < squareQ ∧ squareQ < squareSigma ∧ squareSigma < squareQ^2 ∧
    1 - nExponent (1/2) = (1/2)/4 := by
  simp only [squareSigma, sigma, nExponent, squareQ, squareEnd]
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

/-- Exponent after dividing the first overlap term by the allowed row budget. -/
def firstError (beta degree yExponent : Rat) : Rat :=
  (-3 + 2*beta) + (degree+5-2*beta)*yExponent

/-- Exponent after dividing the second overlap term by the row budget. -/
def secondError (beta degree yExponent : Rat) : Rat :=
  (-3 + beta) + (degree+5-beta)*yExponent

theorem overlap_error_at_square_range :
    firstError (1/2) 3 (1/8) = -9/8 ∧
    secondError (1/2) 3 (1/8) = -25/16 ∧
    firstError (1/2) 6 (1/8) = -3/4 ∧
    secondError (1/2) 6 (1/8) = -19/16 := by
  simp only [firstError, secondError]
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

theorem overlap_error_enlarged_range :
    firstError (1/2) 3 (1/4) = -1/4 ∧
    secondError (1/2) 3 (1/4) = -5/8 := by
  simp only [firstError, secondError]
  constructor <;> grind [Rat.div_def]

def badAtStart (q endpoint : Rat) : Rat := (endpoint-1)/(q-1)
def badAtEnd (q endpoint : Rat) : Rat := (endpoint-1)*q/((q-1)*endpoint)

theorem square_density_endpoints :
    badAtEnd squareQ squareEnd = 1/2 ∧
    badAtStart squareQ squareEnd = 2/7 ∧
    1-badAtEnd squareQ squareEnd = 1/2 ∧
    1-badAtStart squareQ squareEnd = 5/7 := by
  simp only [badAtStart, badAtEnd, squareQ, squareEnd, squareSigma, sigma, nExponent]
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

theorem end_difference_numerator (start oldBad x y : Rat) :
    (oldBad+y-start)*x - (oldBad+x-start)*y = (start-oldBad)*(y-x) := by
  grind

theorem bad_interval_density_nondecreasing (start oldBad x y : Rat)
    (hbad : oldBad ≤ start) (hxy : x ≤ y) :
    (oldBad+x-start)*y ≤ (oldBad+y-start)*x := by
  have h : 0 ≤ (start-oldBad)*(y-x) :=
    Rat.mul_nonneg (by grind) (by grind)
  rw [← end_difference_numerator] at h
  grind

/-- An exact finite normalized mass recursion with geometric start scales. -/
def priorBad : Nat → Rat
  | 0 => 0
  | j+1 => (priorBad j + 3/7) * (2/5)

theorem finite_bad_prior (j : Nat) :
    priorBad j = (2/7)*(1-(2/5 : Rat)^j) := by
  induction j with
  | zero => simp [priorBad] <;> grind [Rat.div_def]
  | succ j ih =>
    simp only [priorBad, ih, Rat.pow_succ]
    grind [Rat.div_def]

theorem finite_bad_end (j : Nat) :
    (priorBad j + 3/7)/(10/7) = 1/2 - (1/5)*(2/5 : Rat)^j := by
  rw [finite_bad_prior]
  grind [Rat.div_def]

theorem general_construction_ratio (beta : Rat) (h : 1+3*beta/2 ≠ 0) :
    sigma beta * nExponent beta = 1 + 3 * beta := by
  have hdivide : (3*beta / (1+3*beta/2)) * (1+3*beta/2) = 3*beta :=
    Rat.div_mul_cancel h
  unfold sigma nExponent
  grind [Rat.div_def]
#print axioms general_construction_ratio
#print axioms square_parameters
#print axioms square_windows
#print axioms overlap_error_at_square_range
#print axioms overlap_error_enlarged_range
#print axioms square_density_endpoints
#print axioms end_difference_numerator
#print axioms bad_interval_density_nondecreasing
#print axioms finite_bad_prior
#print axioms finite_bad_end

end OverlapDensity


