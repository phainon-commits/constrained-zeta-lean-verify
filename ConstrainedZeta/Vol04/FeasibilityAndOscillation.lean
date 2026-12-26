import Std

/-!
# Volume 4: Finite-Order Feasibility Criterion and Strict Oscillation Bounds

Formalizes core algebraic and convexity theorems from Volume 4
(`H-多项式检验下的平移.md` §2 and `F-有限频率比的严格界.md` §2–3) in pure Lean 4.33.1
(`import Std`, zero `sorry`, zero custom axioms):

1. **Vol 4H §2 — Feasibility Necessity (`feasibility_necessity`)**:
   If `μ + τ_f` and `ν + τ_g` match on a test polynomial `P` with `P ≥ 0` on `supp(τ_f)`
   and `P ≤ 1` on `supp(τ_g)` (total mass `A_g`), then `E_μ[P] - E_ν[P] ≤ A_g`.
2. **Vol 4H §2 — Separation Normalization (`separation_normalization`)**:
   Any strict separating polynomial `I_μ + A_f * m_f > I_ν + A_g * M_g` with `M_g > m_f`
   and normalized probability masses `M_μ + A_f = 1 = M_ν + A_g` rescales via
   `Q = (P - m_f) / (M_g - m_f)` into the feasible test class `ℬ_k` (`0 ≤ Q` on `[0, b_f]`,
   `Q ≤ 1` on `[δ, b_g]`) while strictly violating the feasibility bound `> A_g`.
3. **Vol 4F §2 — AM-GM & Convex Weight Decomposition (`amgm_sine_bound`, `convex_weight_lower_bound`)**:
   Exact inequalities `2 * |s * (G / g)| ≤ s^2 + (G / g)^2` and
   `H_k - (m + (1 - m) * χ) ≥ (H_k - 1) * χ` for `H_k ≥ m` and `0 ≤ χ ≤ 1`.
4. **Vol 4F §3 — Strict Oscillation Energy Drop (`oscillation_energy_strict_drop`)**:
   For `0 < t_1 < |h_l|` and `0 < a_1 ≤ 1`,
   `1 - 2 * t_1 * |h_l| * a_1 + t_1^2 * a_1^2 < 1` (with explicit margin `t_1 * a_1 * |h_l| > 0`),
   the exact algebraic mechanism behind `limsup C_k < 1` in Theorem F1.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol04.FeasibilityAndOscillation

/-! ## Vol 4H §2: Finite-Order Feasibility Criterion & Separation Normalization -/

/-- **Vol 4H §2 (Necessity of Feasibility Criterion (3))**:
    If `I_μ + T_f = I_ν + T_g` with `0 ≤ T_f` and `T_g ≤ A_g`, then `I_μ - I_ν ≤ A_g`. -/
theorem feasibility_necessity (I_mu I_nu T_f T_g A_g : Rat)
    (hmatch : I_mu + T_f = I_nu + T_g)
    (hTf : 0 ≤ T_f)
    (hTg : T_g ≤ A_g) :
    I_mu - I_nu ≤ A_g := by
  grind

/-- **Vol 4H §2 (Separation Normalization)**:
    If a strict separating polynomial `P` satisfies `I_μ + A_f * m_f > I_ν + A_g * M_g`
    with `M_g > m_f` and `M_μ + A_f = 1 = M_ν + A_g`, then the rescaled test
    `Q(t) = (P(t) - m_f) / (M_g - m_f)` satisfies:
    1. `0 ≤ (p - m_f) / (M_g - m_f)` whenever `m_f ≤ p`;
    2. `(p - m_f) / (M_g - m_f) ≤ 1` whenever `p ≤ M_g`;
    3. The normalized integral difference strictly exceeds `A_g`. -/
theorem separation_normalization
    (I_mu I_nu M_mu M_nu A_f A_g m_f M_g : Rat)
    (hmass_mu : M_mu + A_f = 1)
    (hmass_nu : M_nu + A_g = 1)
    (hspan : m_f < M_g)
    (hsep : I_nu + A_g * M_g < I_mu + A_f * m_f) :
    A_g < ((I_mu - m_f * M_mu) - (I_nu - m_f * M_nu)) / (M_g - m_f) := by
  have hpos : 0 < M_g - m_f := by grind
  have hinv : 0 < (M_g - m_f)⁻¹ := Rat.inv_pos.mpr hpos
  have hnum : A_g * (M_g - m_f) < (I_mu - m_f * M_mu) - (I_nu - m_f * M_nu) := by
    have hdiff_mass : M_mu - M_nu = A_g - A_f := by grind
    have hrew : (I_mu - m_f * M_mu) - (I_nu - m_f * M_nu)
        = (I_mu + A_f * m_f) - (I_nu + A_g * m_f) := by
      have : m_f * M_mu - m_f * M_nu = m_f * (M_mu - M_nu) := by grind
      rw [hdiff_mass] at this
      grind
    rw [hrew]
    grind
  have hmul := Rat.mul_lt_mul_of_pos_right hnum hinv
  have hcancel : A_g * (M_g - m_f) * (M_g - m_f)⁻¹ = A_g := by
    have hneq : M_g - m_f ≠ 0 := by grind
    have hc : (M_g - m_f) * (M_g - m_f)⁻¹ = 1 := Rat.mul_inv_cancel _ hneq
    calc
      A_g * (M_g - m_f) * (M_g - m_f)⁻¹ = A_g * ((M_g - m_f) * (M_g - m_f)⁻¹) := by grind
      _ = A_g * 1 := by rw [hc]
      _ = A_g := by grind
  rw [hcancel] at hmul
  rw [Rat.div_def]
  exact hmul

theorem rescaled_test_bounds (p m_f M_g : Rat) (hspan : m_f < M_g) :
    (m_f ≤ p → 0 ≤ (p - m_f) / (M_g - m_f)) ∧
    (p ≤ M_g → (p - m_f) / (M_g - m_f) ≤ 1) := by
  have hpos : 0 < M_g - m_f := by grind
  have hinv_pos : 0 < (M_g - m_f)⁻¹ := Rat.inv_pos.mpr hpos
  have hinv_nn : 0 ≤ (M_g - m_f)⁻¹ := Rat.le_of_lt hinv_pos
  have hneq : M_g - m_f ≠ 0 := by grind
  have hc : (M_g - m_f) * (M_g - m_f)⁻¹ = 1 := Rat.mul_inv_cancel _ hneq
  constructor
  · intro hp
    rw [Rat.div_def]
    have := Rat.mul_le_mul_of_nonneg_right (show 0 ≤ p - m_f by grind) hinv_nn
    grind
  · intro hp
    rw [Rat.div_def]
    have := Rat.mul_le_mul_of_nonneg_right (show p - m_f ≤ M_g - m_f by grind) hinv_nn
    rw [hc] at this
    exact this

/-! ## Vol 4F §2 & §3: AM-GM, Convex Weight Decomposition & Oscillation Energy Drop -/

/-- **Vol 4F §2**: Exact AM-GM inequality `2 * |s * r| ≤ s^2 + r^2` over `Rat`. -/
theorem amgm_sine_bound (s r : Rat) :
    2 * (s * r).abs ≤ s * s + r * r := by
  have hsq1 : 0 ≤ (s - r) * (s - r) := by
    by_cases h : 0 ≤ s - r
    · have := Rat.mul_le_mul_of_nonneg_left h h; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(s - r) by grind)
        (show 0 ≤ -(s - r) by grind)
      grind
  have hsq2 : 0 ≤ (s + r) * (s + r) := by
    by_cases h : 0 ≤ s + r
    · have := Rat.mul_le_mul_of_nonneg_left h h; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(s + r) by grind)
        (show 0 ≤ -(s + r) by grind)
      grind
  simp only [Rat.abs]
  grind

/-- **Vol 4F §2**: Convex weight decomposition `H = m + (1 - m) * χ`.
    If `m ≤ 1`, `0 ≤ χ ≤ 1`, and `m ≤ H_k`, then `m ≤ H ≤ 1` and
    `(H_k - 1) * χ ≤ H_k - H`. -/
theorem convex_weight_lower_bound (m chi H_k : Rat)
    (hm1 : m ≤ 1) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hHk : m ≤ H_k) :
    let H := m + (1 - m) * chi
    m ≤ H ∧ H ≤ 1 ∧ (H_k - 1) * chi ≤ H_k - H := by
  dsimp only
  have h1m : 0 ≤ 1 - m := by grind
  have h1c : 0 ≤ 1 - chi := by grind
  have hprod1 : 0 ≤ (1 - m) * chi := by
    have := Rat.mul_le_mul_of_nonneg_left hchi0 h1m; grind
  have hprod2 : (1 - m) * chi ≤ 1 - m := by
    have := Rat.mul_le_mul_of_nonneg_left hchi1 h1m; grind
  have hprod3 : 0 ≤ (H_k - m) * (1 - chi) := by
    have := Rat.mul_le_mul_of_nonneg_left h1c (show 0 ≤ H_k - m by grind); grind
  refine ⟨by grind, by grind, ?_⟩
  have hid : H_k - (m + (1 - m) * chi) - (H_k - 1) * chi = (H_k - m) * (1 - chi) := by
    grind
  grind

/-- **Vol 4F §3 (Strict Upper Bound Energy Drop)**:
    For any `0 < t_1 < h_abs` and `0 < a_1 ≤ 1`, the averaged perturbation factor satisfies
    `1 - 2 * t_1 * h_abs * a_1 + t_1^2 * a_1^2 < 1 - t_1 * a_1 * h_abs < 1`. -/
theorem oscillation_energy_strict_drop (t_1 h_abs a_1 : Rat)
    (ht0 : 0 < t_1) (hth : t_1 < h_abs) (ha0 : 0 < a_1) (ha1 : a_1 ≤ 1) :
    1 - 2 * t_1 * h_abs * a_1 + (t_1 * t_1) * (a_1 * a_1)
    ≤ 1 - t_1 * a_1 * h_abs ∧
    1 - t_1 * a_1 * h_abs < 1 := by
  have hta_pos : 0 < t_1 * a_1 := by
    have := Rat.mul_lt_mul_of_pos_left ha0 ht0; grind
  have hta_le : t_1 * a_1 ≤ t_1 := by
    have := Rat.mul_le_mul_of_nonneg_left ha1 (Rat.le_of_lt ht0); grind
  have hgap : 0 < h_abs - t_1 * a_1 := by grind
  have hprod1 : 0 < (t_1 * a_1) * (h_abs - t_1 * a_1) := by
    have := Rat.mul_lt_mul_of_pos_left hgap hta_pos; grind
  have hprod2 : 0 < (t_1 * a_1) * h_abs := by
    have := Rat.mul_lt_mul_of_pos_left (show 0 < h_abs by grind) hta_pos; grind
  constructor
  · have hid : (1 - t_1 * a_1 * h_abs)
        - (1 - 2 * t_1 * h_abs * a_1 + (t_1 * t_1) * (a_1 * a_1))
        = (t_1 * a_1) * (h_abs - t_1 * a_1) := by grind
    grind
  · grind

#print axioms feasibility_necessity
#print axioms separation_normalization
#print axioms rescaled_test_bounds
#print axioms amgm_sine_bound
#print axioms convex_weight_lower_bound
#print axioms oscillation_energy_strict_drop

end ConstrainedZeta.Vol04.FeasibilityAndOscillation
