import Std

/-!
# Volume 7: Boundary Factor-Three Identities and Exact Dual-Branch Endpoint Counterexample

Formalizes core algebraic and exact-extremal theorems from Volume 7
(`A-边界因子三定理.md` and `I-双支端点的精确反例.md`) in pure Lean 4.33.1 (`import Std`,
zero `sorry`, zero custom axioms):

1. **Vol 7A Theorem A1 & A2 (`factor_three_local_derivative_identity`, `endpoint_shift_correction`)**:
   Exact product-rule identity behind Theorem A2 (`ΔQ - 3 z ΔB = 3 H + M' + 3 z H'`), and the
   exact `c * h / 2` shift when changing the free-end baseline from `z = 0` to `z = c`.
2. **Vol 7I §3 — Exact 3-Regime Quadratic Minimization (`dual_branch_regime1_min`, `dual_branch_regime2_min`, `dual_branch_regime3_min`)**:
   Proves that `q(u, v) = u^2 + 2v^2 - 2ku - 2vs` subject to `u + v ≤ 0, v ≥ 0` achieves its
   exact global minimum in all three regimes:
   - `k ≤ -s/2`: `(k, s/2)`, value `-k^2 - s^2/2`;
   - `-s/2 ≤ k ≤ s`: `(-(s-k)/3, (s-k)/3)`, value `-(s-k)^2/3`;
   - `s ≤ k`: `(0, 0)`, value `0`.
3. **Vol 7I §3 — Exact 4th-Order Perturbation Shifts (`dual_branch_fourth_order_regimes`)**:
   Verifies the exact 4th-order coefficients `-s^2/4 - k^2*s^2/2` (Regime 1) and
   `-(1 + s^2/3)*(s - k)^2/9` (Regime 2) after completing the square in the tangent perturbation.
4. **Vol 7I Theorem I1 — Strict Positivity & Interval Bracket of `V_* - 3 U_*` (`dual_branch_defect_bracket`)**:
   Proves that for any rational `π` in `(3.1415926535, 3.1415926536)`, the exact Theorem I1 defect
   `53/(486 π) - 20848/(91125 π^2) - 30752/(151875 π^3) + 352256/(2278125 π^4)`
   strictly lies in `(0.00658909, 0.00658910)`, proving `V_* - 3 U_* > 0`!
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol07.BoundaryAndDualBranch

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_le_mul_of_nonneg_left h h; grind
  · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

/-! ## Vol 7A Theorems A1 & A2: Boundary Factor-Three Identities -/

/-- **Vol 7A Theorem A2 (Equation (9)–(10) Local Derivative Identity)**:
    If `ΔB = -H'` and `ΔQ = 3*H + M'`, then `ΔQ - 3*z*ΔB = (3*H + 3*z*H') + M'`. -/
theorem factor_three_local_derivative_identity (dB dQ H H' M' z : Rat)
    (hB : dB = -H') (hQ : dQ = 3 * H + M') :
    dQ - 3 * z * dB = (3 * H + 3 * z * H') + M' := by
  grind

/-- **Vol 7A Theorem A1 (Baseline Shift)**:
    If `V_Z = 3*U + (Z/2)*h + δ/2`, then subtracting `(Z - c)*h/2` (baseline at `z = c`)
    yields `3*U + δ/2 + c*h/2`. -/
theorem endpoint_shift_correction (V_Z U Z c h δ : Rat)
    (hA1 : V_Z = 3 * U + (Z / 2) * h + δ / 2) :
    V_Z - ((Z - c) / 2) * h = 3 * U + δ / 2 + (c * h) / 2 := by
  grind [Rat.div_def]

/-! ## Vol 7I §3: Exact 3-Regime Quadratic Minimization at Dual-Branch Endpoint `T = 2` -/

def dualQuad (k s u v : Rat) : Rat :=
  u * u + 2 * (v * v) - 2 * k * u - 2 * v * s

/-- **Vol 7I §3 (Regime 1: `k ≤ -s/2`)**:
    `(k, s/2)` is feasible (`u + v ≤ 0, v ≥ 0`) and globally minimizes `dualQuad k s`
    with minimum `-k^2 - s^2/2`. -/
theorem dual_branch_regime1_min (k s u v : Rat)
    (hs : 0 ≤ s) (hk : k ≤ -s / 2) :
    (k + s / 2 ≤ 0 ∧ 0 ≤ s / 2) ∧
    dualQuad k s k (s / 2) = -(k * k) - (s * s) / 2 ∧
    -(k * k) - (s * s) / 2 ≤ dualQuad k s u v := by
  unfold dualQuad
  have h1 : 0 ≤ (u - k) * (u - k) := rat_sq_nonneg _
  have h2 : 0 ≤ (v - s / 2) * (v - s / 2) := rat_sq_nonneg _
  have hid : u * u + 2 * (v * v) - 2 * k * u - 2 * v * s
      = -(k * k) - (s * s) / 2 + (u - k) * (u - k) + 2 * ((v - s / 2) * (v - s / 2)) := by
    grind [Rat.div_def]
  refine ⟨⟨by grind [Rat.div_def], by grind [Rat.div_def]⟩, ?_, ?_⟩
  · grind [Rat.div_def]
  · grind

/-- **Vol 7I §3 (Regime 2: `-s/2 ≤ k ≤ s`)**:
    `(-(s-k)/3, (s-k)/3)` is feasible and globally minimizes `dualQuad k s` over
    `u + v ≤ 0, v ≥ 0` with minimum `-(s - k)^2 / 3`. -/
theorem dual_branch_regime2_min (k s u v : Rat)
    (hk1 : -s / 2 ≤ k) (hk2 : k ≤ s)
    (hfeas : u + v ≤ 0) :
    let v0 := (s - k) / 3
    (-v0 + v0 ≤ 0 ∧ 0 ≤ v0) ∧
    dualQuad k s (-v0) v0 = -((s - k) * (s - k)) / 3 ∧
    -((s - k) * (s - k)) / 3 ≤ dualQuad k s u v := by
  dsimp only
  unfold dualQuad
  have hsq1 : 0 ≤ (u + v) * (u + v) := rat_sq_nonneg _
  have hsq2 : 0 ≤ (v - (s - k) / 3) * (v - (s - k) / 3) := rat_sq_nonneg _
  -- Exact decomposition with nonnegative dual multiplier λ = 2*(s + 2k)/3 ≥ 0 on -(u + v) ≥ 0
  have hlam : 0 ≤ 2 * (s + 2 * k) / 3 := by grind [Rat.div_def]
  have hneg_uv : 0 ≤ -(u + v) := by grind
  have hpen : 0 ≤ (2 * (s + 2 * k) / 3) * (-(u + v)) := by
    have := Rat.mul_le_mul_of_nonneg_left hneg_uv hlam; grind
  have hid :
      u * u + 2 * (v * v) - 2 * k * u - 2 * v * s
      = -((s - k) * (s - k)) / 3
        + (u + v) * (u + v)
        - 2 * (u + v) * (v - (s - k) / 3)
        + 3 * ((v - (s - k) / 3) * (v - (s - k) / 3))
        + (2 * (s + 2 * k) / 3) * (-(u + v)) := by
    grind [Rat.div_def]
  -- Complete the square in (u + v) and (v - (s - k)/3):
  -- (u + v)^2 - 2(u + v)w + 3w^2 = (u + v - w)^2 + 2w^2 ≥ 0!
  have hsq_comb : 0 ≤ (u + v - (v - (s - k) / 3)) * (u + v - (v - (s - k) / 3)) := rat_sq_nonneg _
  have hid2 :
      u * u + 2 * (v * v) - 2 * k * u - 2 * v * s
      = -((s - k) * (s - k)) / 3
        + (u + v - (v - (s - k) / 3)) * (u + v - (v - (s - k) / 3))
        + 2 * ((v - (s - k) / 3) * (v - (s - k) / 3))
        + (2 * (s + 2 * k) / 3) * (-(u + v)) := by
    grind [Rat.div_def]
  refine ⟨⟨by grind, by grind [Rat.div_def]⟩, ?_, ?_⟩
  · grind [Rat.div_def]
  · grind

/-- **Vol 7I §3 (Regime 3: `s ≤ k`)**:
    `(0, 0)` is feasible and globally minimizes `dualQuad k s` over `u + v ≤ 0, v ≥ 0`
    with minimum `0`. -/
theorem dual_branch_regime3_min (k s u v : Rat)
    (hs : 0 ≤ s) (hk : s ≤ k)
    (hfeas : u + v ≤ 0) (hv : 0 ≤ v) :
    dualQuad k s 0 0 = 0 ∧
    0 ≤ dualQuad k s u v := by
  unfold dualQuad
  have hsq1 : 0 ≤ u * u := rat_sq_nonneg u
  have hsq2 : 0 ≤ v * v := rat_sq_nonneg v
  have hk_nn : 0 ≤ k := by grind
  have hpen1 : 0 ≤ 2 * k * (-(u + v)) := by
    have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(u + v) by grind) (show 0 ≤ 2 * k by grind)
    grind
  have hpen2 : 0 ≤ 2 * (k - s) * v := by
    have := Rat.mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * (k - s) by grind)
    grind
  have hid : u * u + 2 * (v * v) - 2 * k * u - 2 * v * s
      = u * u + 2 * (v * v) + 2 * k * (-(u + v)) + 2 * (k - s) * v := by
    grind
  exact ⟨by grind, by grind⟩

/-- **Vol 7I §3 (Exact 4th-Order Coefficients after Perturbation Shift)**:
    Verifies both Regime 1 (`-s^2/4 - k^2*s^2/2`) and Regime 2 (`-(1 + s^2/3)*(s - k)^2/9`). -/
theorem dual_branch_fourth_order_regimes (k s : Rat) :
    (let u := k
     let v := s / 2;
     -(v * v) * (1 - s * s) - (v * v * (s * s) + (u * u) * (s * s) / 2)
     = -(s * s) / 4 - (k * k) * (s * s) / 2) ∧
    (let v := (s - k) / 3;
     -(v * v) * (1 - s * s) - 4 * (s * s) * (v * v) / 3
     = -(1 + (s * s) / 3) * ((s - k) * (s - k)) / 9) := by
  constructor <;> (dsimp only; grind [Rat.div_def])

/-! ## Vol 7I Theorem I1: Strict Positivity & Interval Bracket of `V_* - 3 U_*` -/

/-- Exact rational expression of Theorem I1 as a function of `π`. -/
def dualBranchDefect (pi : Rat) : Rat :=
  53 / (486 * pi)
  - 20848 / (91125 * (pi * pi))
  - 30752 / (151875 * (pi * pi * pi))
  + 352256 / (2278125 * (pi * pi * pi * pi))

/-- **Vol 7I Theorem I1 (Interval Certificate)**:
    For any `π ∈ [3.1415926535, 3.1415926536]`, the dual-branch defect `V_* - 3 U_*`
    strictly lies in `(0.00658909, 0.00658910)` — in particular `V_* - 3 U_* > 0`,
    proving that one-sided factor-three fails at the dual-branch endpoint `T = 2`. -/
theorem dual_branch_defect_bracket (pi : Rat)
    (hlo : (31415926535 / 10000000000 : Rat) ≤ pi)
    (hhi : pi ≤ (31415926536 / 10000000000 : Rat)) :
    (658909 / 100000000 : Rat) < dualBranchDefect pi ∧
    dualBranchDefect pi < (658910 / 100000000 : Rat) := by
  let lo : Rat := 31415926535 / 10000000000
  let hi : Rat := 31415926536 / 10000000000
  have hlo_pos : 0 < lo := by grind [Rat.div_def]
  have hpi_pos : 0 < pi := by grind
  have hhi_pos : 0 < hi := by grind
  -- Power monotonicity on positive rationals
  have hpow2 : lo * lo ≤ pi * pi ∧ pi * pi ≤ hi * hi := by
    refine ⟨?_, ?_⟩
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt hlo_pos))
        (Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hpi_pos))
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hhi (Rat.le_of_lt hpi_pos))
        (Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hhi_pos))
  have hpow3 : lo * lo * lo ≤ pi * pi * pi ∧ pi * pi * pi ≤ hi * hi * hi := by
    have hlo2_pos : 0 < lo * lo := by
      have := Rat.mul_lt_mul_of_pos_left hlo_pos hlo_pos; grind
    have hpi2_pos : 0 < pi * pi := by
      have := Rat.mul_lt_mul_of_pos_left hpi_pos hpi_pos; grind
    refine ⟨?_, ?_⟩
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt hlo2_pos))
        (Rat.mul_le_mul_of_nonneg_right hpow2.1 (Rat.le_of_lt hpi_pos))
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hhi (Rat.le_of_lt hpi2_pos))
        (Rat.mul_le_mul_of_nonneg_right hpow2.2 (Rat.le_of_lt hhi_pos))
  have hpow4 : lo * lo * lo * lo ≤ pi * pi * pi * pi ∧ pi * pi * pi * pi ≤ hi * hi * hi * hi := by
    have hlo3_pos : 0 < lo * lo * lo := by
      have h1 := Rat.mul_lt_mul_of_pos_left hlo_pos hlo_pos
      have h2 := Rat.mul_lt_mul_of_pos_left hlo_pos (show 0 < lo * lo by grind)
      grind
    have hpi3_pos : 0 < pi * pi * pi := by
      have h1 := Rat.mul_lt_mul_of_pos_left hpi_pos hpi_pos
      have h2 := Rat.mul_lt_mul_of_pos_left hpi_pos (show 0 < pi * pi by grind)
      grind
    refine ⟨?_, ?_⟩
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt hlo3_pos))
        (Rat.mul_le_mul_of_nonneg_right hpow3.1 (Rat.le_of_lt hpi_pos))
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hhi (Rat.le_of_lt hpi3_pos))
        (Rat.mul_le_mul_of_nonneg_right hpow3.2 (Rat.le_of_lt hhi_pos))
  -- Reciprocal monotonicity helper: 0 < a ≤ b → b⁻¹ ≤ a⁻¹
  have hinv_le : ∀ a b : Rat, 0 < a → a ≤ b → b⁻¹ ≤ a⁻¹ := by
    intro a b ha hab
    have hb : 0 < b := by grind
    have ha_inv : 0 < a⁻¹ := Rat.inv_pos.mpr ha
    have hb_inv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
    have h1 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt ha_inv)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hb_inv)
    have hca : a⁻¹ * a = 1 := Rat.inv_mul_cancel a (by grind)
    have hcb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
    have hl : a⁻¹ * a * b⁻¹ = b⁻¹ := by rw [hca]; grind
    have hr : a⁻¹ * b * b⁻¹ = a⁻¹ := by
      calc a⁻¹ * b * b⁻¹ = a⁻¹ * (b * b⁻¹) := by grind
        _ = a⁻¹ * 1 := by rw [hcb]
        _ = a⁻¹ := by grind
    rw [hl, hr] at h2
    exact h2
  have hlo2_pos : 0 < lo * lo := by
    have := Rat.mul_lt_mul_of_pos_left hlo_pos hlo_pos; grind
  have hpi2_pos : 0 < pi * pi := by
    have := Rat.mul_lt_mul_of_pos_left hpi_pos hpi_pos; grind
  have hlo3_pos : 0 < lo * lo * lo := by
    have := Rat.mul_lt_mul_of_pos_left hlo_pos hlo2_pos; grind
  have hpi3_pos : 0 < pi * pi * pi := by
    have := Rat.mul_lt_mul_of_pos_left hpi_pos hpi2_pos; grind
  have hlo4_pos : 0 < lo * lo * lo * lo := by
    have := Rat.mul_lt_mul_of_pos_left hlo_pos hlo3_pos; grind
  have hpi4_pos : 0 < pi * pi * pi * pi := by
    have := Rat.mul_lt_mul_of_pos_left hpi_pos hpi3_pos; grind
  -- Term-by-term interval bounds using c / (k * x) = (c / k) * x⁻¹
  have h1_lo : hi⁻¹ ≤ pi⁻¹ := hinv_le pi hi hpi_pos hhi
  have h1_hi : pi⁻¹ ≤ lo⁻¹ := hinv_le lo pi hlo_pos hlo
  have h2_lo : (hi * hi)⁻¹ ≤ (pi * pi)⁻¹ := hinv_le (pi * pi) (hi * hi) hpi2_pos hpow2.2
  have h2_hi : (pi * pi)⁻¹ ≤ (lo * lo)⁻¹ := hinv_le (lo * lo) (pi * pi) hlo2_pos hpow2.1
  have h3_lo : (hi * hi * hi)⁻¹ ≤ (pi * pi * pi)⁻¹ := hinv_le _ _ hpi3_pos hpow3.2
  have h3_hi : (pi * pi * pi)⁻¹ ≤ (lo * lo * lo)⁻¹ := hinv_le _ _ hlo3_pos hpow3.1
  have h4_lo : (hi * hi * hi * hi)⁻¹ ≤ (pi * pi * pi * pi)⁻¹ := hinv_le _ _ hpi4_pos hpow4.2
  have h4_hi : (pi * pi * pi * pi)⁻¹ ≤ (lo * lo * lo * lo)⁻¹ := hinv_le _ _ hlo4_pos hpow4.1
  -- Rewrite dualBranchDefect into linear combination of reciprocals
  have hmul_inv : ∀ c k x : Rat, k ≠ 0 → x ≠ 0 → c / (k * x) = (c / k) * x⁻¹ := by
    intro c k x hk hx
    have hkx : k * x ≠ 0 := by
      intro h; cases Rat.mul_eq_zero.mp h with
      | inl h0 => exact hk h0
      | inr h0 => exact hx h0
    have h1 : (k * x) * (k⁻¹ * x⁻¹) = 1 := by
      have hki := Rat.mul_inv_cancel k hk
      have hxi := Rat.mul_inv_cancel x hx
      calc (k * x) * (k⁻¹ * x⁻¹) = (k * k⁻¹) * (x * x⁻¹) := by grind
        _ = 1 * 1 := by rw [hki, hxi]
        _ = 1 := by grind
    have h2 := Rat.inv_mul_cancel (k * x) hkx
    have hinv_eq : (k * x)⁻¹ = k⁻¹ * x⁻¹ := by
      calc (k * x)⁻¹ = (k * x)⁻¹ * 1 := by grind
        _ = (k * x)⁻¹ * ((k * x) * (k⁻¹ * x⁻¹)) := by rw [← h1]
        _ = ((k * x)⁻¹ * (k * x)) * (k⁻¹ * x⁻¹) := by grind
        _ = 1 * (k⁻¹ * x⁻¹) := by rw [h2]
        _ = k⁻¹ * x⁻¹ := by grind
    rw [Rat.div_def, Rat.div_def, hinv_eq]; grind
  have hdef : dualBranchDefect pi
      = (53 / 486 : Rat) * pi⁻¹
        - (20848 / 91125 : Rat) * (pi * pi)⁻¹
        - (30752 / 151875 : Rat) * (pi * pi * pi)⁻¹
        + (352256 / 2278125 : Rat) * (pi * pi * pi * pi)⁻¹ := by
    unfold dualBranchDefect
    rw [hmul_inv 53 486 pi (by decide) (by grind),
        hmul_inv 20848 91125 (pi * pi) (by decide) (by grind),
        hmul_inv 30752 151875 (pi * pi * pi) (by decide) (by grind),
        hmul_inv 352256 2278125 (pi * pi * pi * pi) (by decide) (by grind)]
  rw [hdef]
  have hlower_comb :
      (53 / 486 : Rat) * hi⁻¹
      - (20848 / 91125 : Rat) * (lo * lo)⁻¹
      - (30752 / 151875 : Rat) * (lo * lo * lo)⁻¹
      + (352256 / 2278125 : Rat) * (hi * hi * hi * hi)⁻¹
      ≤ (53 / 486 : Rat) * pi⁻¹
        - (20848 / 91125 : Rat) * (pi * pi)⁻¹
        - (30752 / 151875 : Rat) * (pi * pi * pi)⁻¹
        + (352256 / 2278125 : Rat) * (pi * pi * pi * pi)⁻¹ := by
    have t1 := Rat.mul_le_mul_of_nonneg_left h1_lo (show 0 ≤ (53 / 486 : Rat) by grind [Rat.div_def])
    have t2 := Rat.mul_le_mul_of_nonneg_left h2_hi (show 0 ≤ (20848 / 91125 : Rat) by grind [Rat.div_def])
    have t3 := Rat.mul_le_mul_of_nonneg_left h3_hi (show 0 ≤ (30752 / 151875 : Rat) by grind [Rat.div_def])
    have t4 := Rat.mul_le_mul_of_nonneg_left h4_lo (show 0 ≤ (352256 / 2278125 : Rat) by grind [Rat.div_def])
    grind
  have hupper_comb :
      (53 / 486 : Rat) * pi⁻¹
      - (20848 / 91125 : Rat) * (pi * pi)⁻¹
      - (30752 / 151875 : Rat) * (pi * pi * pi)⁻¹
      + (352256 / 2278125 : Rat) * (pi * pi * pi * pi)⁻¹
      ≤ (53 / 486 : Rat) * lo⁻¹
        - (20848 / 91125 : Rat) * (hi * hi)⁻¹
        - (30752 / 151875 : Rat) * (hi * hi * hi)⁻¹
        + (352256 / 2278125 : Rat) * (lo * lo * lo * lo)⁻¹ := by
    have t1 := Rat.mul_le_mul_of_nonneg_left h1_hi (show 0 ≤ (53 / 486 : Rat) by grind [Rat.div_def])
    have t2 := Rat.mul_le_mul_of_nonneg_left h2_lo (show 0 ≤ (20848 / 91125 : Rat) by grind [Rat.div_def])
    have t3 := Rat.mul_le_mul_of_nonneg_left h3_lo (show 0 ≤ (30752 / 151875 : Rat) by grind [Rat.div_def])
    have t4 := Rat.mul_le_mul_of_nonneg_left h4_hi (show 0 ≤ (352256 / 2278125 : Rat) by grind [Rat.div_def])
    grind
  have hnum_lo : (658909 / 100000000 : Rat) <
      (53 / 486 : Rat) * hi⁻¹
      - (20848 / 91125 : Rat) * (lo * lo)⁻¹
      - (30752 / 151875 : Rat) * (lo * lo * lo)⁻¹
      + (352256 / 2278125 : Rat) * (hi * hi * hi * hi)⁻¹ := by
    dsimp only [lo, hi]; grind [Rat.div_def]
  have hnum_hi :
      (53 / 486 : Rat) * lo⁻¹
      - (20848 / 91125 : Rat) * (hi * hi)⁻¹
      - (30752 / 151875 : Rat) * (hi * hi * hi)⁻¹
      + (352256 / 2278125 : Rat) * (lo * lo * lo * lo)⁻¹
      < (658910 / 100000000 : Rat) := by
    dsimp only [lo, hi]; grind [Rat.div_def]
  exact ⟨by grind, by grind⟩

#print axioms factor_three_local_derivative_identity
#print axioms endpoint_shift_correction
#print axioms dual_branch_regime1_min
#print axioms dual_branch_regime2_min
#print axioms dual_branch_regime3_min
#print axioms dual_branch_fourth_order_regimes
#print axioms dual_branch_defect_bracket

end ConstrainedZeta.Vol07.BoundaryAndDualBranch
