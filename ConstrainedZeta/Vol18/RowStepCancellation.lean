import Std

namespace RowStepCancellation

/-- Highest Euler jet in a forward logarithmic step with leading length
4y. The four successive entries come from the factorials in the
Taylor expansion of the uncorrected term. -/
def forwardJet (y w₁ w₂ w₃ : Rat) : Rat :=
  w₁ + (4 * y) / 2 * w₂ + (4 * y)^2 / 6 * w₃

/-- Highest jets in the differences of y DW and y^2 D^2W. -/
def firstCorrectionJet (y w₂ w₃ : Rat) : Rat :=
  y * w₂ + y * (4 * y) / 2 * w₃

def secondCorrectionJet (y w₃ : Rat) : Rat :=
  y^2 * w₃

theorem cancel_third_band (c₃ y w₁ w₂ : Rat) :
    w₁ + (4 * y) / 2 * w₂ + (c₃ - 2) * y * w₂ =
      w₁ + c₃ * y * w₂ := by
  grind [Rat.div_def]

theorem cancel_third_and_fourth_bands (c₃ c₄ y w₁ w₂ w₃ : Rat) :
    forwardJet y w₁ w₂ w₃ +
        (c₃ - 2) * firstCorrectionJet y w₂ w₃ +
        (c₄ - 8 / 3 - 2 * (c₃ - 2)) * secondCorrectionJet y w₃ =
      w₁ + c₃ * y * w₂ + c₄ * y^2 * w₃ := by
  grind [forwardJet, firstCorrectionJet, secondCorrectionJet, Rat.div_def]

#print axioms cancel_third_band
#print axioms cancel_third_and_fourth_bands

end RowStepCancellation
