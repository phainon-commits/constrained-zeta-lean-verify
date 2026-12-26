import Std

/-!
# Volume 10: Sign-Changing Kernels, Turning-Point Classification, and Hurwitz–Pólya Partial Fractions

Formalizes core theorems from Volume 10 (`A-一次变号核与所有阶导数的转向判据.md`)
in pure Lean 4.33.1 (`import Std`, zero `sorry`, zero custom axioms):

1. **Vol 10A Theorem A1 (`turning_sign_distinct_order`, `turning_sign_degenerate_inflection`)**:
   Complete sign classification of `-(b - α)(b - C)` across the three cases `α < C`, `C < α`,
   and `α = C` (horizontal inflection point, strictly negative for all `b ≠ α`).
2. **Vol 10A §3 — Hurwitz–Pólya Partial-Fraction Monotonicity (`partial_fraction_strict_decreasing`)**:
   For every pole `a2 > 0` and any `w1 < w2` on the same side of `a2` (`w2 < a2` or `a2 < w1`),
   `w2 / (w2 - a2) < w1 / (w1 - a2)`.
3. **Vol 10A §3 — Absence of Non-Real Roots (`partial_fraction_imag_part_neg`)**:
   For `w = x + i y` with `y > 0` and `a2 > 0`, the imaginary part of `w / (w - a2)` is
   `-a2 * y / ((x - a2)^2 + y^2) < 0`, so every positive-residue sum `c_0 + ∑ c_j w / (w - a_j^2)`
   has strictly negative imaginary part in the upper half-plane (hence all roots are real).
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol10.TurningSignCriteria

/-! ## Vol 10A Theorem A1: Sign Classification of `-(b - α)(b - C)` -/

/-- **Vol 10A Theorem A1 (Non-Degenerate Case `lo < hi`)**:
    `-(b - lo)(b - hi)` is strictly negative on `(-∞, lo)`, strictly positive on `(lo, hi)`,
    and strictly negative on `(hi, ∞)` (so `lo` is a strict local min and `hi` is a strict local max). -/
theorem turning_sign_distinct_order (lo hi b : Rat) (_h : lo < hi) :
    (b < lo → -(b - lo) * (b - hi) < 0) ∧
    (lo < b → b < hi → 0 < -(b - lo) * (b - hi)) ∧
    (hi < b → -(b - lo) * (b - hi) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    have h1 : 0 < lo - b := by grind
    have h2 : 0 < hi - b := by grind
    have hm := Rat.mul_lt_mul_of_pos_left h2 h1
    grind
  · intro h1 h2
    have ha : 0 < b - lo := by grind
    have hb : 0 < hi - b := by grind
    have hm := Rat.mul_lt_mul_of_pos_left hb ha
    grind
  · intro hb
    have h1 : 0 < b - lo := by grind
    have h2 : 0 < b - hi := by grind
    have hm := Rat.mul_lt_mul_of_pos_left h2 h1
    grind

/-- **Vol 10A Theorem A1 (Degenerate Case `α = C`)**:
    `-(b - α)^2 ≤ 0` everywhere and `< 0` for every `b ≠ α` (horizontal inflection point). -/
theorem turning_sign_degenerate_inflection (α b : Rat) :
    -(b - α) * (b - α) ≤ 0 ∧ (b ≠ α → -(b - α) * (b - α) < 0) := by
  constructor
  · by_cases h : 0 ≤ b - α
    · have := Rat.mul_le_mul_of_nonneg_left h h; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(b - α) by grind)
        (show 0 ≤ -(b - α) by grind)
      grind
  · intro hneq
    by_cases h : 0 < b - α
    · have := Rat.mul_lt_mul_of_pos_left h h; grind
    · have hpos : 0 < -(b - α) := by grind
      have := Rat.mul_lt_mul_of_pos_left hpos hpos; grind

/-! ## Vol 10A §3: Hurwitz–Pólya Partial-Fraction Monotonicity & Real-Root Property -/

/-- **Vol 10A §3 (Equation (8) Strict Decrease Between Consecutive Real Poles)**:
    For `a2 > 0` and `w1 < w2` on the same side of `a2`, `w2 / (w2 - a2) < w1 / (w1 - a2)`. -/
theorem partial_fraction_strict_decreasing (a2 w1 w2 : Rat)
    (ha : 0 < a2) (hw : w1 < w2)
    (hsame : (w2 < a2) ∨ (a2 < w1)) :
    w2 / (w2 - a2) < w1 / (w1 - a2) := by
  have hd1 : w1 - a2 ≠ 0 := by cases hsame <;> grind
  have hd2 : w2 - a2 ≠ 0 := by cases hsame <;> grind
  have hprod_pos : 0 < (w1 - a2) * (w2 - a2) := by
    cases hsame with
    | inl hlt =>
      have h1 : 0 < a2 - w1 := by grind
      have h2 : 0 < a2 - w2 := by grind
      have := Rat.mul_lt_mul_of_pos_left h2 h1; grind
    | inr hgt =>
      have h1 : 0 < w1 - a2 := by grind
      have h2 : 0 < w2 - a2 := by grind
      have := Rat.mul_lt_mul_of_pos_left h2 h1; grind
  have hdiff : w1 / (w1 - a2) - w2 / (w2 - a2)
      = (a2 * (w2 - w1)) / ((w1 - a2) * (w2 - a2)) := by
    have hinv1 := Rat.mul_inv_cancel (w1 - a2) hd1
    have hinv2 := Rat.mul_inv_cancel (w2 - a2) hd2
    have hp_neq : (w1 - a2) * (w2 - a2) ≠ 0 := by grind
    have hinvp : ((w1 - a2) * (w2 - a2))⁻¹ = (w1 - a2)⁻¹ * (w2 - a2)⁻¹ := by
      have h1 : ((w1 - a2) * (w2 - a2)) * ((w1 - a2)⁻¹ * (w2 - a2)⁻¹) = 1 := by
        calc ((w1 - a2) * (w2 - a2)) * ((w1 - a2)⁻¹ * (w2 - a2)⁻¹)
            = ((w1 - a2) * (w1 - a2)⁻¹) * ((w2 - a2) * (w2 - a2)⁻¹) := by grind
          _ = 1 * 1 := by rw [hinv1, hinv2]
          _ = 1 := by grind
      have h2 := Rat.inv_mul_cancel ((w1 - a2) * (w2 - a2)) hp_neq
      calc ((w1 - a2) * (w2 - a2))⁻¹ = ((w1 - a2) * (w2 - a2))⁻¹ * 1 := by grind
        _ = ((w1 - a2) * (w2 - a2))⁻¹ * (((w1 - a2) * (w2 - a2)) * ((w1 - a2)⁻¹ * (w2 - a2)⁻¹)) := by rw [← h1]
        _ = (((w1 - a2) * (w2 - a2))⁻¹ * ((w1 - a2) * (w2 - a2))) * ((w1 - a2)⁻¹ * (w2 - a2)⁻¹) := by grind
        _ = 1 * ((w1 - a2)⁻¹ * (w2 - a2)⁻¹) := by rw [h2]
        _ = (w1 - a2)⁻¹ * (w2 - a2)⁻¹ := by grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def, hinvp]
    grind
  have hnum_pos : 0 < a2 * (w2 - w1) := by
    have := Rat.mul_lt_mul_of_pos_left (show 0 < w2 - w1 by grind) ha; grind
  have hinv_pos : 0 < ((w1 - a2) * (w2 - a2))⁻¹ := Rat.inv_pos.mpr hprod_pos
  have hq_pos : 0 < (a2 * (w2 - w1)) / ((w1 - a2) * (w2 - a2)) := by
    rw [Rat.div_def]
    have := Rat.mul_lt_mul_of_pos_left hinv_pos hnum_pos; grind
  grind

/-- **Vol 10A §3 (Hurwitz–Pólya Imaginary-Part Sign)**:
    For `w = x + i y` with `y > 0` and `a2 > 0`, the imaginary part of `w / (w - a2)` is
    `-a2 * y / ((x - a2)^2 + y^2) < 0` (ruling out non-real roots of Equation (8)). -/
theorem partial_fraction_imag_part_neg (a2 x y : Rat)
    (ha : 0 < a2) (hy : 0 < y) :
    let denom := (x - a2) * (x - a2) + y * y
    (y * (x - a2) - x * y) / denom = -(a2 * y) / denom ∧
    -(a2 * y) / denom < 0 := by
  dsimp only
  have hsq1 : 0 ≤ (x - a2) * (x - a2) := by
    by_cases h : 0 ≤ x - a2
    · have := Rat.mul_le_mul_of_nonneg_left h h; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(x - a2) by grind)
        (show 0 ≤ -(x - a2) by grind)
      grind
  have hsq2 : 0 < y * y := by
    have := Rat.mul_lt_mul_of_pos_left hy hy; grind
  have hden_pos : 0 < (x - a2) * (x - a2) + y * y := by grind
  have hinv_pos : 0 < ((x - a2) * (x - a2) + y * y)⁻¹ := Rat.inv_pos.mpr hden_pos
  have hnum_pos : 0 < a2 * y := by
    have := Rat.mul_lt_mul_of_pos_left hy ha; grind
  constructor
  · grind [Rat.div_def]
  · rw [Rat.div_def]
    have hm := Rat.mul_lt_mul_of_pos_left hinv_pos hnum_pos
    grind

#print axioms turning_sign_distinct_order
#print axioms turning_sign_degenerate_inflection
#print axioms partial_fraction_strict_decreasing
#print axioms partial_fraction_imag_part_neg

end ConstrainedZeta.Vol10.TurningSignCriteria
