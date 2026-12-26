import Std

namespace DriftMargin

/-- Common denominator of one endpoint value in C(6). -/
def endpointDen (z k : Rat) : Rat := z * (z + k)

def endpointNum (z k : Rat) : Rat :=
  (z * (z + k) + 3 * z + 2 * (z + k)) * (1 + k - 2 * z * z)

/-- Cleared numerator of the difference of the two endpoint values. -/
def endpointDifference (x y k : Rat) : Rat :=
  endpointNum y k * endpointDen x k - endpointNum x k * endpointDen y k

def commonDen (x y k : Rat) : Rat := endpointDen x k * endpointDen y k

def positiveNumerator (x y k : Rat) : Rat :=
  (2 * (x + y) + 4) * commonDen x y k
    + 3 * (1 - k) * (1 + 2 * k) * x * y
    + (1 + k) * (x + k) * (y + k)

def clearedResidual (x y k : Rat) : Rat :=
  endpointDifference x y k -
    (x - y) * (6 * commonDen x y k + (1 + k) * (x + k) * (y + k))

theorem endpoint_long_division (z k : Rat) :
    endpointNum z k =
      (-2 * z * z - 10 * z + 1 + 7 * k) * endpointDen z k
        + 3 * (1 + k - 2 * k * k) * z + 2 * (1 + k) * (z + k) := by
  grind [endpointNum, endpointDen]

/-- This is C(7) after the divided difference and both endpoint
denominators are cleared. No sign assumptions are needed for the identity. -/
theorem cleared_residual_identity (x y k : Rat) :
    clearedResidual x y k = (x - y) * positiveNumerator x y k := by
  unfold clearedResidual endpointDifference positiveNumerator commonDen endpointNum endpointDen
  grind

theorem positive_numerator (x y k : Rat) (hx : 0 < x) (hy : 0 < y)
    (hk : 0 < k) (hk1 : k < 1) : 0 < positiveNumerator x y k := by
  have hxk : 0 < x + k := by grind
  have hyk : 0 < y + k := by grind
  have hden : 0 < commonDen x y k := by
    unfold commonDen endpointDen
    exact Rat.mul_pos (Rat.mul_pos hx hxk) (Rat.mul_pos hy hyk)
  have hfirst : 0 < (2 * (x + y) + 4) * commonDen x y k :=
    Rat.mul_pos (by grind) hden
  have hsecond : 0 < 3 * (1 - k) * (1 + 2 * k) * x * y :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) (by grind)) (by grind)) hx) hy
  have hthird : 0 < (1 + k) * (x + k) * (y + k) :=
    Rat.mul_pos (Rat.mul_pos (by grind) hxk) hyk
  unfold positiveNumerator
  grind

theorem cleared_residual_pos (x y k : Rat) (hy : 0 < y) (hyx : y < x)
    (hk : 0 < k) (hk1 : k < 1) : 0 < clearedResidual x y k := by
  rw [cleared_residual_identity]
  exact Rat.mul_pos (by grind) (positive_numerator x y k (by grind) hy hk hk1)

def alpha (mass w curvature : Rat) : Rat :=
  -(5 / 2) * (w - 1) - 2 * (mass - 1) - 6 + curvature / 2

def gamma (mass w : Rat) : Rat :=
  ((w - 1) - 2 * (mass - 1) - 4) / 6

theorem alpha_minus_three_gamma (mass w curvature : Rat) :
    alpha mass w curvature - 3 * gamma mass w = (curvature - 6 * w - 2 * mass) / 2 := by
  grind [alpha, gamma, Rat.div_def]

/-- The two input equations are C(5)–(6) after clearing the
denominators in the endpoint formulas for the mass and curvature. -/
theorem drift_margin (x y k mass curvature : Rat)
    (hy : 0 < y) (hyx : y < x) (hk : 0 < k) (hk1 : k < 1)
    (hmass : mass * (x * y) = k * (1 + k))
    (hcurvature : curvature * ((x - y) * commonDen x y k) =
      (2 * k) * endpointDifference x y k) :
    0 < alpha mass (2 * k) curvature - 3 * gamma mass (2 * k) := by
  have hx : 0 < x := by grind
  have hxk : 0 < x + k := by grind
  have hyk : 0 < y + k := by grind
  have hden : 0 < commonDen x y k := by
    unfold commonDen endpointDen
    exact Rat.mul_pos (Rat.mul_pos hx hxk) (Rat.mul_pos hy hyk)
  have hscaledMass : mass * commonDen x y k = k * (1 + k) * (x + k) * (y + k) := by
    calc
      mass * commonDen x y k = (mass * (x * y)) * (x + k) * (y + k) := by
        grind [commonDen, endpointDen]
      _ = _ := by rw [hmass]
  have hscaledResidual :
      (curvature - 6 * (2 * k) - 2 * mass) * ((x - y) * commonDen x y k) =
        (2 * k) * clearedResidual x y k := by
    unfold clearedResidual
    -- Expose both hypothesized products as complete factors.
    calc
      _ = curvature * ((x - y) * commonDen x y k) -
          (2 * k) * ((x - y) * (6 * commonDen x y k)) -
          2 * (x - y) * (mass * commonDen x y k) := by grind
      _ = _ := by rw [hcurvature, hscaledMass]; grind
  have hpositive : 0 < (2 * k) * clearedResidual x y k :=
    Rat.mul_pos (Rat.mul_pos (by decide) hk) (cleared_residual_pos x y k hy hyx hk hk1)
  have hfactor : 0 < (x - y) * commonDen x y k := Rat.mul_pos (by grind) hden
  have hgap : 0 < curvature - 6 * (2 * k) - 2 * mass :=
    (Rat.mul_pos_iff_of_pos_right hfactor).mp (hscaledResidual ▸ hpositive)
  rw [alpha_minus_three_gamma]
  grind [Rat.div_def]

theorem negative_denominator_ratio_lt_three (a g : Rat)
    (hneg : g < 0) (hgap : 0 < a - 3 * g) : a / g < 3 := by
  have hg0 : g ≠ 0 := by grind
  have hcancel : a / g * g = a := Rat.div_mul_cancel hg0
  have hproduct : 0 < (3 - a / g) * (-g) := by
    have heq : (3 - a / g) * (-g) = a - 3 * g := by grind
    rw [heq]
    exact hgap
  have hfactor : 0 < -g := by grind
  have hresult := (Rat.mul_pos_iff_of_pos_right hfactor).mp hproduct
  grind
theorem memory_exponent_margin (a : Rat) (hlo : 2 < a) (hhi : a < 3) :
    ∃ delta : Rat, 0 < delta ∧ delta < 1 / 4 ∧ (a - 2) * (1 + 2 * delta) < 1 := by
  let delta : Rat := (3 - a) / 8
  refine ⟨delta, ?_, ?_, ?_⟩
  · dsimp [delta]
    grind [Rat.div_def]
  · dsimp [delta]
    grind [Rat.div_def]
  · have hidentity : 1 - (a - 2) * (1 + 2 * delta) = (3 - a) * (1 - (a - 2) / 4) := by
      dsimp [delta]
      grind [Rat.div_def]
    have hpos : 0 < (3 - a) * (1 - (a - 2) / 4) :=
      Rat.mul_pos (by grind) (by grind [Rat.div_def])
    grind
#print axioms endpoint_long_division
#print axioms cleared_residual_identity
#print axioms positive_numerator
#print axioms cleared_residual_pos
#print axioms alpha_minus_three_gamma
#print axioms drift_margin

#print axioms negative_denominator_ratio_lt_three

#print axioms memory_exponent_margin

end DriftMargin



