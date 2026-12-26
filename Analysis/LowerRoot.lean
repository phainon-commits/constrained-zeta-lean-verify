import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Volume II A §2.4. The d-th root of an open upper tail. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

def tailRoot (μ : Measure ℝ) (d : ℕ) (z : ℝ) := (μ.real (Ioi z)) ^ ((d:ℝ)⁻¹)

theorem tailRoot_nonneg (μ : Measure ℝ) (d : ℕ) (z : ℝ) :
    0 ≤ tailRoot μ d z :=
  Real.rpow_nonneg measureReal_nonneg _

theorem tailRoot_pow (μ : Measure ℝ) {d : ℕ} (hd : 0 < d) (z : ℝ) :
    tailRoot μ d z ^ d = μ.real (Ioi z) :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne'

end
end ConstrainedZeta.Hidden.Endpoint
