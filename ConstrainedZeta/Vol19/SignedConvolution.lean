import Std

namespace SignedConvolution

/-- The algebraic step after applying Y∂_Y−2, treating X as constant.
The exponent on Y−X is m+1, so its derivative does not need a negative power. -/
theorem basis_step (x y : Rat) (l m : Nat) :
    ((m : Rat) + 1) * y * x^l * (y-x)^m - 2*x^l*(y-x)^(m+1) =
      ((m : Rat) - 1) * x^l * (y-x)^(m+1) +
        ((m : Rat) + 1) * x^(l+1) * (y-x)^m := by
  simp only [Rat.pow_succ]
  grind

structure Jets where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat

def raiseStep (r : Rat) (v : Jets) : Jets :=
  ⟨(r-2)*v.c0, (r-3)*v.c1+r*v.c0,
    (r-4)*v.c2+(r-1)*v.c1, (r-5)*v.c3+(r-2)*v.c2⟩

def cubic (r : Rat) : Jets :=
  raiseStep r (raiseStep r (raiseStep r ⟨1, 0, 0, 0⟩))

theorem cubic_coefficients (r : Rat) :
    (cubic r).c0 = (r-2)^3 ∧
    (cubic r).c1 = r * ((r-2)^2 + (r-2)*(r-3) + (r-3)^2) ∧
    (cubic r).c2 = 3*r*(r-1)*(r-3) ∧
    (cubic r).c3 = r*(r-1)*(r-2) := by
  simp only [cubic, raiseStep]
  repeat' apply And.intro
  all_goals grind

theorem cubic_nonnegative (r : Rat) (hr : 3 ≤ r) :
    0 ≤ (cubic r).c0 ∧ 0 ≤ (cubic r).c1 ∧ 0 ≤ (cubic r).c2 ∧ 0 ≤ (cubic r).c3 := by
  obtain ⟨h0, h1, h2, h3⟩ := cubic_coefficients r
  rw [h0, h1, h2, h3]
  have hpos : 0 ≤ r := by grind
  have ha : 0 ≤ r-2 := by grind
  have hb : 0 ≤ r-3 := by grind
  have hc : 0 ≤ r-1 := by grind
  have hsa : 0 ≤ (r-2)^2 := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    exact Rat.mul_nonneg ha ha
  have hsb : 0 ≤ (r-3)^2 := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    exact Rat.mul_nonneg hb hb
  have hab := Rat.mul_nonneg ha hb
  have h3r := Rat.mul_nonneg (a := 3) (by decide) hpos
  refine ⟨?_, Rat.mul_nonneg hpos (by grind),
    Rat.mul_nonneg (Rat.mul_nonneg h3r hc) hb,
    Rat.mul_nonneg (Rat.mul_nonneg hpos hc) ha⟩
  simp only [Rat.pow_succ]
  simpa only [Rat.pow_zero, Rat.one_mul] using Rat.mul_nonneg (Rat.mul_nonneg ha ha) ha

theorem supported_indices_nonnegative (j l : Rat) (hj : 6 ≤ j) (hl : l ≤ 3) :
    0 ≤ (cubic (j-l)).c0 ∧ 0 ≤ (cubic (j-l)).c1 ∧
    0 ≤ (cubic (j-l)).c2 ∧ 0 ≤ (cubic (j-l)).c3 := by
  exact cubic_nonnegative (j-l) (by grind)

/-- Contributions of the two central-moment bounds are
sqrt(j/k) and j^3/k, up to constant factors. -/
def momentExponents (s : Rat) : Rat × Rat := ((s-1)/2, 3*s-1)

theorem moment_budget_margins :
    (momentExponents (28/100)).1 = -9/25 ∧
    (momentExponents (28/100)).2 = -4/25 ∧
    (momentExponents (1/3)).2 = 0 ∧
    (momentExponents (9/100)).1 + 1/4 < 0 ∧
    (momentExponents (9/100)).2 + 1/4 < 0 := by
  simp only [momentExponents]
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

/-- The two bounds in F(4), with the positive denominator Y−X
cleared. Here j-i is a lower bound for the surviving exponent. -/
theorem pointwise_ratio_bracket (x y j i r : Rat)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hrj : r ≤ j) (hir : j-i ≤ r) :
    (j-i-2)*y ≤ (r-2)*(y-x)+r*x ∧ (r-2)*(y-x)+r*x ≤ j*y := by
  have hy : 0 ≤ y := by grind
  have hA : 0 ≤ (r-(j-i))*y := Rat.mul_nonneg (by grind) hy
  have hB : 0 ≤ (j-r)*y := Rat.mul_nonneg (by grind) hy
  constructor <;> grind

theorem cutoff_window_exponents :
    (28/100 : Rat)/3 - 9/100 = 1/300 ∧
    3*(9/100 : Rat) - 1/3 = -19/300 ∧
    (9/100 : Rat) - (1/4)/3 = 1/150 := by
  constructor
  · grind [Rat.div_def]
  · constructor <;> grind [Rat.div_def]

theorem low_degree_envelope_factor (y : Rat) :
    32*y^5-(1+y)^5 = (y-1)*(31*y^4+26*y^3+16*y^2+6*y+1) := by
  grind
#print axioms basis_step
#print axioms cubic_coefficients
#print axioms cubic_nonnegative
#print axioms supported_indices_nonnegative
#print axioms moment_budget_margins

#print axioms pointwise_ratio_bracket
#print axioms cutoff_window_exponents
#print axioms low_degree_envelope_factor

end SignedConvolution



