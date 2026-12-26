import Std

/-!
# Volume 6: Factor-Three Theorem — Multiplier Algebra, Contact-Zone Identities & Fourth-Order Elimination

Formalizes core algebraic theorems from Volume 6 (`A-因子三定理与逐次消去证明.md` and
`F-接触对称与四阶消元.md`) in pure Lean 4.33.1 (`import Std`, zero `sorry`, zero custom axioms):

1. **Vol 6A §1.1 — Operator Symbol `A = P - I` (`symbol_A_formula`, `symbol_A_nonneg`)**:
   For `m = 2*j + 1`, `m^2 - 1 = 4*j*(j + 1)`, which vanishes at `j = 0` and is nonnegative
   for every `j : Int`.
2. **Vol 6A §2.1 & 6F §2.1 — Energy & Triple-Mode Pairing Identities**:
   - `energy_pairing_coeff_match`: `2 - (m_n - m_l)^2 / 2 = 2 - s * (m_n - m_l)` whenever
     `m_n - m_l ∈ {0, 2*s}` with `s ∈ {-1, 1}`.
   - `triple_odd_indicator_identity`: For odd `m_i, m_j` and `m_l ∈ {-1, 1}` with
     `m_i + m_j + m_l ∈ {-1, 1}`, `2 * 1_{m_i + m_j = 0} = 2 + m_l * (m_i + m_j)`.
   - `triple_square_identity`: Whenever `(m_i + m_j - m_sum)^2 = 1`,
     `2 * m_sum * (m_i + m_j) = m_i^2 + m_j^2 + m_sum^2 + 2 * m_i * m_j - 1`.
3. **Vol 6A §2.1 — Contact-Zone Pointwise Identities (`contact_zone_pointwise_identities`)**:
   With `w = -max(r, 0)/2`, `b = max(-r, 0)`, `u = -|r|/2`, `v = r * u`, proves for every `r : Rat`:
   `b = -2*w - r`, `r*w = -2*w^2`, `w = u/2 - r/4`, `w^2 = r^2/8 - v/4`, and `u^2 = r^2/4`.
4. **Vol 6F §2.3 — Completing-the-Square Elimination (`complete_square_free_zone`)**:
   `2*g^2 + (A_w + 2*d^2)*g = 2*(g + d^2/2 + A_w/4)^2 - d^4/2 - A_w*d^2/2 - A_w^2/8`,
   certifying the unique free-zone minimizer `g = -d^2/2 - A_w/4`.
5. **Vol 6A Theorem A1 — Factor-Three Pairing (`factor_three_from_pairing`)**:
   From `V_f + V_neg = 6 * U_f` and `V_f = V_neg`, deduces `V_f = 3 * U_f`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol06.FactorThreeAlgebra

/-! ## Operator Symbol `A = P - I` and Fourier Pairing Identities -/

/-- **Vol 6A §1.1**: The non-zero symbol of `A = P - I` is `(2j + 1)^2 - 1 = 4j(j + 1) ≥ 0`. -/
theorem symbol_A_formula (j : Int) :
    (2 * j + 1) * (2 * j + 1) - 1 = 4 * j * (j + 1) ∧
    0 ≤ 4 * j * (j + 1) := by
  constructor
  · grind
  · by_cases h : 0 ≤ j
    · have h1 : 0 ≤ j + 1 := by omega
      have hmul := Int.mul_nonneg h h1
      grind
    · have h2 : 0 ≤ -j := by omega
      have h3 : 0 ≤ -(j + 1) := by omega
      have hmul := Int.mul_nonneg h2 h3
      grind

/-- **Vol 6A §2.1**: Matching coefficients in `E_T(a) = ⟨2fa^2 - faPa + f(Da)^2⟩ = 2⟨fa^2 + ξaDa⟩`. -/
theorem energy_pairing_coeff_match (dm s : Rat)
    (hs : s = 1 ∨ s = -1)
    (hdm : dm = 0 ∨ dm = 2 * s) :
    2 - (dm * dm) / 2 = 2 - s * dm := by
  cases hs with
  | inl hs1 =>
    cases hdm with
    | inl h0 => rw [hs1, h0]; grind [Rat.div_def]
    | inr h2 => rw [hs1, h2]; grind [Rat.div_def]
  | inr hsm =>
    cases hdm with
    | inl h0 => rw [hsm, h0]; grind [Rat.div_def]
    | inr h2 => rw [hsm, h2]; grind [Rat.div_def]

/-- **Vol 6F §2.1 (Equation (2) mode coefficient)**:
    For odd `m_i, m_j` and `m_l ∈ {-1, 1}` with `m_i + m_j + m_l ∈ {-1, 1}`,
    `2 * 1_{m_i + m_j = 0} = 2 + m_l * (m_i + m_j)`. -/
theorem triple_odd_indicator_identity (mi mj ml : Int)
    (hml : ml = 1 ∨ ml = -1)
    (hsum : mi + mj + ml = 1 ∨ mi + mj + ml = -1) :
    (if mi + mj = 0 then (2 : Int) else 0) = 2 + ml * (mi + mj) := by
  cases hml with
  | inl h1 =>
    cases hsum with
    | inl s1 =>
      have h0 : mi + mj = 0 := by omega
      simp [h0, h1]
    | inr sm =>
      have h2 : mi + mj = -2 := by omega
      simp [h2, h1]
  | inr hm =>
    cases hsum with
    | inl s1 =>
      have h2 : mi + mj = 2 := by omega
      simp [h2, hm]
    | inr sm =>
      have h0 : mi + mj = 0 := by omega
      simp [h0, hm]

/-- **Vol 6F §2.1 (Equation (3) triple-mode square identity)**:
    Whenever `(m_i + m_j - m_sum)^2 = 1`,
    `2 * m_sum * (m_i + m_j) = m_i^2 + m_j^2 + m_sum^2 + 2 * m_i * m_j - 1`. -/
theorem triple_square_identity (mi mj msum : Int)
    (h : (mi + mj - msum) * (mi + mj - msum) = 1) :
    2 * msum * (mi + mj) = mi * mi + mj * mj + msum * msum + 2 * mi * mj - 1 := by
  grind

/-! ## Contact-Zone Pointwise Identities & Fourth-Order Completing-the-Square -/

def posPart (x : Rat) : Rat := if 0 ≤ x then x else 0

/-- **Vol 6A §2.1**: Exact pointwise relations between `r, w, b, u, v` for every `r : Rat`. -/
theorem contact_zone_pointwise_identities (r : Rat) :
    let w := -posPart r / 2
    let b := posPart (-r)
    let u := -r.abs / 2
    let v := r * u
    (b = -2 * w - r) ∧
    (r * w = -2 * (w * w)) ∧
    (w = u / 2 - r / 4) ∧
    (w * w = (r * r) / 8 - v / 4) ∧
    (u * u = (r * r) / 4) := by
  dsimp only [posPart, Rat.abs]
  by_cases h : 0 ≤ r
  · have hn : ¬ (0 ≤ -r) ∨ r = 0 := by
      by_cases h0 : r = 0
      · exact Or.inr h0
      · exact Or.inl (by grind)
    cases hn with
    | inl hneg =>
      simp only [h, hneg, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind [Rat.div_def]
    | inr h0 =>
      subst h0
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind [Rat.div_def]
  · have hpos : 0 ≤ -r := by grind
    simp only [h, hpos, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind [Rat.div_def]

/-- **Vol 6F §2.3 (Completing-the-Square Elimination in Free Zone)**:
    Minimizing `2*g^2 + (A_w + 2*d^2)*g` over `g : Rat` achieves its unique global minimum
    `-d^4/2 - A_w*d^2/2 - A_w^2/8` at `g = -d^2/2 - A_w/4`. -/
theorem complete_square_free_zone (g d Aw : Rat) :
    2 * (g * g) + (Aw + 2 * (d * d)) * g
    = 2 * ((g + (d * d) / 2 + Aw / 4) * (g + (d * d) / 2 + Aw / 4))
      - (d * d * d * d) / 2 - (Aw * (d * d)) / 2 - (Aw * Aw) / 8 ∧
    -(d * d * d * d) / 2 - (Aw * (d * d)) / 2 - (Aw * Aw) / 8
    ≤ 2 * (g * g) + (Aw + 2 * (d * d)) * g := by
  have hid :
      2 * (g * g) + (Aw + 2 * (d * d)) * g
      = 2 * ((g + (d * d) / 2 + Aw / 4) * (g + (d * d) / 2 + Aw / 4))
        - (d * d * d * d) / 2 - (Aw * (d * d)) / 2 - (Aw * Aw) / 8 := by
    grind [Rat.div_def]
  have hsq : 0 ≤ (g + (d * d) / 2 + Aw / 4) * (g + (d * d) / 2 + Aw / 4) := by
    by_cases h : 0 ≤ g + (d * d) / 2 + Aw / 4
    · have := Rat.mul_le_mul_of_nonneg_left h h; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(g + (d * d) / 2 + Aw / 4) by grind)
        (show 0 ≤ -(g + (d * d) / 2 + Aw / 4) by grind)
      grind
  exact ⟨hid, by grind⟩

/-- **Vol 6A Theorem A1 (Factor-Three Pairing)**:
    From `V_f + V_neg = 6 * U_f` and `V_f = V_neg`, we have `V_f = 3 * U_f`. -/
theorem factor_three_from_pairing (V_f V_neg U_f : Rat)
    (hpair : V_f + V_neg = 6 * U_f)
    (hsym : V_f = V_neg) :
    V_f = 3 * U_f := by
  grind

#print axioms symbol_A_formula
#print axioms energy_pairing_coeff_match
#print axioms triple_odd_indicator_identity
#print axioms triple_square_identity
#print axioms contact_zone_pointwise_identities
#print axioms complete_square_free_zone
#print axioms factor_three_from_pairing

end ConstrainedZeta.Vol06.FactorThreeAlgebra
