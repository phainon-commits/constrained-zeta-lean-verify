import Std

/-!
# Volume 3: Moment Gap Separation (`Δ_2 = 1/4`, `R_2^all = 2a_0 - 1`) and Finite-Order Identifiability

Formalizes core algebraic and exact-extremal theorems from Volume 3
(`D-两种误差的精确差距.md` and `I-有限阶判定.md`) in pure Lean 4.33.1 (`import Std`,
zero `sorry`, zero custom axioms):

1. **Vol 3I — Theorem I2 (`wronskian_degree_bound`, `wronskian_contradiction_at_2D2_3D`)**:
   Exact Wronskian pole-vs-zero degree bound `2s(2D+2) - s(s+1) ≤ 2(2D^2 + 3D - 2)` for all
   `D ≥ 2` and `1 ≤ s ≤ 2D - 1`, forcing `k ≤ 2D^2 + 3D - 1` whenever the order inequality holds.
2. **Vol 3D §10.1 — Variance Monotonicity (`variance_poly_strict_mono`)**:
   `V(x) = x^3/3 - x^4/4` is strictly increasing on `[0, 1]`, proved via an explicit
   sum-of-nonnegative-terms factorization of `12 * (V(u) - V(a))`.
3. **Vol 3D §10.1 — Exact Two-Moment Optimal Gap (`delta2_upper_bound`)**:
   For `a, u ∈ [0, 1]` with `a - a^2/2 = δ + u^2/2` and `V(a) ≤ V(u)`, we have `a ≤ u`
   and `δ ≤ 1/4`.
4. **Vol 3D §10.1 — Exact Attainment & Gauss–Radau Witness (`delta2_attainment_moments`, `gauss_radau_two_moment_witness`)**:
   Both `f(x) = min(x, 1/2)` and `g(x) = 1/4 + max(0, x - 1/2)` have `(m_1, m_2) = (3/8, 1/6)`
   with gap `1/4`, while the two-point Gauss–Radau law `(15/16) δ_{1/3} + (1/16) δ_1` matches
   `(1, 3/8, 1/6)` with minimum support point `1/3`.
5. **Vol 3D §10.1 — Cubic and quotient algebra**:
   The numerator minus `(2a - 1)` times the denominator equals `C(a) = 1 - 2a + a^2 - a^3/3`.
   The denominator is positive, and `C` has opposite signs at `0.677814` and `0.677815`.
   The real extremum and its strict bounds are proved in `Analysis/RealExtremum.lean`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol03.MomentGapAndIdentifiability

/-! ## Vol 3I Theorem I2: Wronskian Pole-vs-Zero Degree Bound -/

/-- **Vol 3I Theorem I2**: For every `D ≥ 2` and `1 ≤ s ≤ 2*D - 1`,
    `2 * s * (2*D + 2) - s * (s + 1) ≤ 2 * (2*D^2 + 3*D - 2)` (in `Int`). -/
theorem wronskian_degree_bound (D s : Int) (_hD : 2 ≤ D) (_hs1 : 1 ≤ s) (hs2 : s ≤ 2 * D - 1) :
    2 * s * (2 * D + 2) - s * (s + 1) ≤ 2 * (2 * D * D + 3 * D - 2) := by
  have hdiff :
      2 * (2 * D * D + 3 * D - 2) - (2 * s * (2 * D + 2) - s * (s + 1))
      = (2 * D - 1 - s) * (2 * D + 4 - s) := by
    grind
  have h1 : 0 ≤ 2 * D - 1 - s := by omega
  have h2 : 0 ≤ 2 * D + 4 - s := by omega
  have hprod : 0 ≤ (2 * D - 1 - s) * (2 * D + 4 - s) := Int.mul_nonneg h1 h2
  grind

/-- **Vol 3I Theorem I2 (Contradiction at `k ≥ 2D^2 + 3D`)**:
    Any `k` satisfying the Wronskian order inequality `2*(k - 1) + s*(s + 1) ≤ 2*s*(2D + 2)`
    for some `1 ≤ s ≤ 2D - 1` must satisfy `k ≤ 2D^2 + 3D - 1`. -/
theorem wronskian_contradiction_at_2D2_3D (D s k : Int)
    (hD : 2 ≤ D) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * D - 1)
    (horder : 2 * (k - 1) + s * (s + 1) ≤ 2 * s * (2 * D + 2)) :
    k ≤ 2 * D * D + 3 * D - 1 := by
  have hdeg := wronskian_degree_bound D s hD hs1 hs2
  grind

/-! ## Vol 3D §10.1: Exact Two-Moment Gap (`Δ_2 = 1/4`) and `R_2^all` -/

/-- Exact variance polynomial `V(x) = x^3 / 3 - x^4 / 4` of `f_a(x) = min(x, a)` and `g_u(x)`. -/
def varPoly (x : Rat) : Rat :=
  (x * x * x) / 3 - (x * x * x * x) / 4

/-- Explicit positivity factorization of `12 * (V(u) - V(a))` on `[0, 1]`. -/
theorem varPoly_diff_factor (a u : Rat) :
    12 * (varPoly u - varPoly a)
    = (u - a) * (3 * u * u * (1 - u) + 3 * a * a * (1 - a)
        + u * u * (1 - a) + a * a * (1 - u) + u * a * (4 - 2 * u - 2 * a)) := by
  unfold varPoly
  grind [Rat.div_def]

/-- **Vol 3D §10.1**: `V(x) = x^3/3 - x^4/4` is strictly increasing on `[0, 1]`. -/
theorem variance_poly_strict_mono (a u : Rat)
    (ha0 : 0 ≤ a) (hau : a < u) (hu1 : u ≤ 1) :
    varPoly a < varPoly u := by
  have hu_pos : 0 < u := by grind
  have h1u : 0 ≤ 1 - u := by grind
  have h1a_pos : 0 < 1 - a := by grind
  have h1a : 0 ≤ 1 - a := by grind
  have h4 : 0 ≤ 4 - 2 * u - 2 * a := by grind
  have ht1 : 0 ≤ 3 * u * u * (1 - u) := by
    have hsq : 0 ≤ u * u := by
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos); grind
    have h3 : 0 ≤ 3 * u * u := by grind
    have := Rat.mul_le_mul_of_nonneg_left h1u h3; grind
  have ht2 : 0 ≤ 3 * a * a * (1 - a) := by
    have hsq : 0 ≤ a * a := by
      have := Rat.mul_le_mul_of_nonneg_left ha0 ha0; grind
    have h3 : 0 ≤ 3 * a * a := by grind
    have := Rat.mul_le_mul_of_nonneg_left h1a h3; grind
  have ht3 : 0 < u * u * (1 - a) := by
    have hsq : 0 < u * u := by
      have := Rat.mul_lt_mul_of_pos_left hu_pos hu_pos; grind
    have := Rat.mul_lt_mul_of_pos_left h1a_pos hsq; grind
  have ht4 : 0 ≤ a * a * (1 - u) := by
    have hsq : 0 ≤ a * a := by
      have := Rat.mul_le_mul_of_nonneg_left ha0 ha0; grind
    have := Rat.mul_le_mul_of_nonneg_left h1u hsq; grind
  have ht5 : 0 ≤ u * a * (4 - 2 * u - 2 * a) := by
    have hua : 0 ≤ u * a := by
      have := Rat.mul_le_mul_of_nonneg_left ha0 (Rat.le_of_lt hu_pos); grind
    have := Rat.mul_le_mul_of_nonneg_left h4 hua; grind
  have hsum : 0 < 3 * u * u * (1 - u) + 3 * a * a * (1 - a)
      + u * u * (1 - a) + a * a * (1 - u) + u * a * (4 - 2 * u - 2 * a) := by grind
  have hdiff_pos : 0 < u - a := by grind
  have hprod : 0 < (u - a) * (3 * u * u * (1 - u) + 3 * a * a * (1 - a)
      + u * u * (1 - a) + a * a * (1 - u) + u * a * (4 - 2 * u - 2 * a)) := by
    have := Rat.mul_lt_mul_of_pos_left hsum hdiff_pos; grind
  rw [← varPoly_diff_factor] at hprod
  grind

/-- **Vol 3D §10.1 (`Δ_2 ≤ 1/4`)**:
    For `a, u ∈ [0, 1]` matching the first moment `a - a^2/2 = δ + u^2/2`
    and satisfying the variance comparison `V(a) ≤ V(u)`, we have `a ≤ u` and `δ ≤ 1/4`. -/
theorem delta2_upper_bound (a u δ : Rat)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
    (hmean : a - (a * a) / 2 = δ + (u * u) / 2)
    (hvar : varPoly a ≤ varPoly u) :
    a ≤ u ∧ δ ≤ (1 / 4 : Rat) := by
  have hau : a ≤ u := by
    by_cases h : u < a
    · have hstrict := variance_poly_strict_mono u a hu0 h ha1
      grind
    · grind
  have hu2 : a * a ≤ u * u := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hau ha0
    have h2 := Rat.mul_le_mul_of_nonneg_right hau hu0
    exact Rat.le_trans h1 h2
  have hsq : 0 ≤ (a - (1 / 2 : Rat)) * (a - (1 / 2 : Rat)) := by
    by_cases h : 0 ≤ a - (1 / 2 : Rat)
    · have := Rat.mul_le_mul_of_nonneg_left h h; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(a - (1 / 2 : Rat)) by grind)
        (show 0 ≤ -(a - (1 / 2 : Rat)) by grind)
      grind
  constructor
  · exact hau
  · grind [Rat.div_def]

/-- **Vol 3D §10.1 (Attainment of `Δ_2 = 1/4`)**:
    Exact piecewise polynomial moments of `f(x) = min(x, 1/2)` and
    `g(x) = 1/4 + max(0, x - 1/2)` on `[0, 1]`:
    both have `(m_1, m_2) = (3/8, 1/6)` while `min g - min f = 1/4`. -/
theorem delta2_attainment_moments :
    -- ∫_0^{1/2} x dx + ∫_{1/2}^1 (1/2) dx = 1/8 + 1/4 = 3/8
    ((1 / 2 : Rat) * (1 / 2) / 2 + (1 / 2) * (1 / 2) = 3 / 8) ∧
    -- ∫_0^{1/2} x^2 dx + ∫_{1/2}^1 (1/2)^2 dx = 1/24 + 1/8 = 1/6
    ((1 / 2 : Rat) * (1 / 2) * (1 / 2) / 3 + (1 / 4) * (1 / 2) = 1 / 6) ∧
    -- ∫_0^{1/2} (1/4) dx + ∫_{1/2}^1 (x - 1/4) dx = 1/8 + ((1/2 - 1/4) - (1/8 - 1/8)) = 3/8
    ((1 / 4 : Rat) * (1 / 2) + (((1 : Rat) * 1 / 2 - 1 / 4) - ((1 / 2) * (1 / 2) / 2 - (1 / 4) * (1 / 2))) = 3 / 8) ∧
    -- ∫_0^{1/2} (1/4)^2 dx + ∫_{1/2}^1 (x - 1/4)^2 dx = 1/32 + ((3/4)^3 - (1/4)^3)/3 = 1/6
    ((1 / 16 : Rat) * (1 / 2) + (((3 / 4 : Rat) * (3 / 4) * (3 / 4) - (1 / 4) * (1 / 4) * (1 / 4)) / 3) = 1 / 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [Rat.div_def]

/-- **Vol 3D §10.1 (Gauss–Radau 2-Point Witness)**:
    The discrete law `(15/16) δ_{1/3} + (1/16) δ_1` has total mass `1`,
    first moment `3/8`, and second moment `1/6`, with left support endpoint `1/3 > 1/4`. -/
theorem gauss_radau_two_moment_witness :
    ((15 / 16 : Rat) + 1 / 16 = 1) ∧
    ((15 / 16 : Rat) * (1 / 3) + (1 / 16) * 1 = 3 / 8) ∧
    ((15 / 16 : Rat) * ((1 / 3) * (1 / 3)) + (1 / 16) * (1 * 1) = 1 / 6) ∧
    ((1 / 4 : Rat) < 1 / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [Rat.div_def]

/-- The cubic `C(a) = 1 - 2a + a^2 - a^3/3` determining the worst-case `R_2^all`. -/
def r2Cubic (a : Rat) : Rat :=
  1 - 2 * a + a * a - (a * a * a) / 3

/-- The numerator of the quotient in Vol 3D §10.1. -/
def r2Numerator (a : Rat) : Rat :=
  a - 3 * (a * a) / 2 + 2 * (a * a * a) / 3

/-- The denominator of the quotient in Vol 3D §10.1. -/
def r2Denominator (a : Rat) : Rat :=
  1 - a + (a * a) / 2

/-- The cubic is the remainder after subtracting `(2a - 1)D(a)` from `N(a)`. -/
theorem r2_all_remainder_identity (a : Rat) :
    r2Numerator a - (2 * a - 1) * r2Denominator a = r2Cubic a := by
  unfold r2Numerator r2Denominator r2Cubic
  grind [Rat.div_def]

/-- The denominator is positive on all of `ℚ`. -/
theorem r2_all_denominator_pos (a : Rat) : 0 < r2Denominator a := by
  have hsq : 0 ≤ (a - 1) * (a - 1) := by
    by_cases ha : 0 ≤ a - 1
    · have h := Rat.mul_le_mul_of_nonneg_left ha ha
      grind
    · have ha' : 0 ≤ 1 - a := by grind
      have h := Rat.mul_le_mul_of_nonneg_left ha' ha'
      grind
  unfold r2Denominator
  grind [Rat.div_def]

/-- Exact opposite signs at the endpoints of the real root bracket. -/
theorem r2_all_root_bracket :
    0 < r2Cubic (677814 / 1000000 : Rat) ∧
    r2Cubic (677815 / 1000000 : Rat) < 0 := by
  unfold r2Cubic
  constructor <;> grind [Rat.div_def]

#print axioms wronskian_degree_bound
#print axioms wronskian_contradiction_at_2D2_3D
#print axioms variance_poly_strict_mono
#print axioms delta2_upper_bound
#print axioms delta2_attainment_moments
#print axioms gauss_radau_two_moment_witness
#print axioms r2_all_remainder_identity
#print axioms r2_all_denominator_pos
#print axioms r2_all_root_bracket

end ConstrainedZeta.Vol03.MomentGapAndIdentifiability
