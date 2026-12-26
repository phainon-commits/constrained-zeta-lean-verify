import Std

/-!
# Volume 8: Exact Pure Top-Frequency Finite Correction and Mean-Shift Monotonicity

Formalizes core exact-value and monotonicity theorems from Volume 8
(`I-纯顶频有限修正的精确值.md`) in pure Lean 4.33.1 (`import Std`, zero `sorry`,
zero custom axioms):

1. **Vol 8I Theorem I1 (`top_frequency_exact_bracket`)**:
   For any `π ∈ [3.1415926535, 3.1415926536]`, the pure top-frequency finite correction
   `-17/(135 π^2) + 2752/(84375 π^4)` lies strictly in `(-0.012424126, -0.012424125)`
   (and in particular is strictly negative).
2. **Vol 8I §2–3 Cross-Check Identities (`top_frequency_two_routes_agree`)**:
   Verifies that the boundary remainders in Section 2 (`1/8 + q/24 - q^2/16 = 397/3072` at `q = 1/8`)
   and the direct stationary-point difference in Section 3 (`∫ E_4^* - 3 ∫ z E_3^* + tail`)
   produce the exact same rational coefficients `(0, -17/135, 2752/84375)`.
3. **Vol 8I §4 Strictly Decreasing Mean-Shift Cubic (`mean_shift_derivative_neg`)**:
   Proves that for every `π ≥ 3` and every `a : Rat`, the derivative of the mean-shift cubic
   `R_fin(cos(Ny) + a)` is strictly negative (`P'(a) < 0`), via exact completing-the-square
   to its global maximum `-69/512 + 105/(1024 π^2) + 640/(729 π^4) < 0`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol08.TopFrequencyExact

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_le_mul_of_nonneg_left h h; grind
  · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

theorem rat_inv_le_of_pos_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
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

theorem rat_div_mul_split (c k x : Rat) (hk : k ≠ 0) (hx : x ≠ 0) :
    c / (k * x) = (c / k) * x⁻¹ := by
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

/-- Exact top-frequency finite correction as a rational function of `π`. -/
def topFreqCorr (pi : Rat) : Rat :=
  -17 / (135 * (pi * pi)) + 2752 / (84375 * (pi * pi * pi * pi))

/-- **Vol 8I Theorem I1 (Exact Interval Certificate)**:
    For any `π ∈ [3.1415926535, 3.1415926536]`,
    `-0.012424126 < -17/(135 π^2) + 2752/(84375 π^4) < -0.012424125`. -/
theorem top_frequency_exact_bracket (pi : Rat)
    (hlo : (31415926535 / 10000000000 : Rat) ≤ pi)
    (hhi : pi ≤ (31415926536 / 10000000000 : Rat)) :
    (-12424126 / 1000000000 : Rat) < topFreqCorr pi ∧
    topFreqCorr pi < (-12424125 / 1000000000 : Rat) := by
  let lo : Rat := 31415926535 / 10000000000
  let hi : Rat := 31415926536 / 10000000000
  have hlo_pos : 0 < lo := by grind [Rat.div_def]
  have hpi_pos : 0 < pi := by grind
  have hhi_pos : 0 < hi := by grind
  have hlo2_pos : 0 < lo * lo := by
    have := Rat.mul_lt_mul_of_pos_left hlo_pos hlo_pos; grind
  have hpi2_pos : 0 < pi * pi := by
    have := Rat.mul_lt_mul_of_pos_left hpi_pos hpi_pos; grind
  have hlo4_pos : 0 < lo * lo * lo * lo := by
    have h := Rat.mul_lt_mul_of_pos_left hlo2_pos hlo2_pos; grind
  have hpi4_pos : 0 < pi * pi * pi * pi := by
    have h := Rat.mul_lt_mul_of_pos_left hpi2_pos hpi2_pos; grind
  have hpow2 : lo * lo ≤ pi * pi ∧ pi * pi ≤ hi * hi := by
    refine ⟨?_, ?_⟩
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt hlo_pos))
        (Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hpi_pos))
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hhi (Rat.le_of_lt hpi_pos))
        (Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hhi_pos))
  have hpow4 : lo * lo * lo * lo ≤ pi * pi * pi * pi ∧ pi * pi * pi * pi ≤ hi * hi * hi * hi := by
    have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hpow2.1 (Rat.le_of_lt hlo2_pos))
        (Rat.mul_le_mul_of_nonneg_right hpow2.1 (Rat.le_of_lt hpi2_pos))
    have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hpow2.2 (Rat.le_of_lt hpi2_pos))
        (Rat.mul_le_mul_of_nonneg_right hpow2.2 (show 0 ≤ hi * hi by
          have := Rat.mul_lt_mul_of_pos_left hhi_pos hhi_pos; grind))
    refine ⟨by grind, by grind⟩
  have h2_lo : (hi * hi)⁻¹ ≤ (pi * pi)⁻¹ := rat_inv_le_of_pos_le hpi2_pos hpow2.2
  have h2_hi : (pi * pi)⁻¹ ≤ (lo * lo)⁻¹ := rat_inv_le_of_pos_le hlo2_pos hpow2.1
  have h4_lo : (hi * hi * hi * hi)⁻¹ ≤ (pi * pi * pi * pi)⁻¹ := rat_inv_le_of_pos_le hpi4_pos hpow4.2
  have h4_hi : (pi * pi * pi * pi)⁻¹ ≤ (lo * lo * lo * lo)⁻¹ := rat_inv_le_of_pos_le hlo4_pos hpow4.1
  have hdef : topFreqCorr pi
      = (-17 / 135 : Rat) * (pi * pi)⁻¹ + (2752 / 84375 : Rat) * (pi * pi * pi * pi)⁻¹ := by
    unfold topFreqCorr
    rw [rat_div_mul_split (-17) 135 (pi * pi) (by decide) (by grind),
        rat_div_mul_split 2752 84375 (pi * pi * pi * pi) (by decide) (by grind)]
  rw [hdef]
  have hlower_comb :
      (-17 / 135 : Rat) * (lo * lo)⁻¹ + (2752 / 84375 : Rat) * (hi * hi * hi * hi)⁻¹
      ≤ (-17 / 135 : Rat) * (pi * pi)⁻¹ + (2752 / 84375 : Rat) * (pi * pi * pi * pi)⁻¹ := by
    have t1 := Rat.mul_le_mul_of_nonneg_left h2_hi (show 0 ≤ (17 / 135 : Rat) by grind [Rat.div_def])
    have t2 := Rat.mul_le_mul_of_nonneg_left h4_lo (show 0 ≤ (2752 / 84375 : Rat) by grind [Rat.div_def])
    grind [Rat.div_def]
  have hupper_comb :
      (-17 / 135 : Rat) * (pi * pi)⁻¹ + (2752 / 84375 : Rat) * (pi * pi * pi * pi)⁻¹
      ≤ (-17 / 135 : Rat) * (hi * hi)⁻¹ + (2752 / 84375 : Rat) * (lo * lo * lo * lo)⁻¹ := by
    have t1 := Rat.mul_le_mul_of_nonneg_left h2_lo (show 0 ≤ (17 / 135 : Rat) by grind [Rat.div_def])
    have t2 := Rat.mul_le_mul_of_nonneg_left h4_hi (show 0 ≤ (2752 / 84375 : Rat) by grind [Rat.div_def])
    grind [Rat.div_def]
  have hnum_lo : (-12424126 / 1000000000 : Rat) <
      (-17 / 135 : Rat) * (lo * lo)⁻¹ + (2752 / 84375 : Rat) * (hi * hi * hi * hi)⁻¹ := by
    dsimp only [lo, hi]; grind [Rat.div_def]
  have hnum_hi :
      (-17 / 135 : Rat) * (hi * hi)⁻¹ + (2752 / 84375 : Rat) * (lo * lo * lo * lo)⁻¹
      < (-12424125 / 1000000000 : Rat) := by
    dsimp only [lo, hi]; grind [Rat.div_def]
  exact ⟨by grind, by grind⟩

/-- **Vol 8I §2–3 Cross-Check**: Both integration routes yield the exact same rational coefficients
    `(0, -17/135, 2752/84375)` for `(1, 1/π^2, 1/π^4)`. -/
theorem top_frequency_two_routes_agree :
    let q : Rat := 1 / 8
    -- Section 2 boundary remainder cancels -397/3072
    (1 / 8 + q / 24 - (q * q) / 16 = 397 / 3072) ∧
    -- Section 3 constant term: -1313/15360 - 3*(9/160) + (11/32 - 1/16 - 5*q/24 - q^2/16) = 0
    ((-1313 / 15360 : Rat) - 3 * (9 / 160) + (11 / 32 - 1 / 16 - 5 * q / 24 - (q * q) / 16) = 0) ∧
    -- Section 3 1/π^2 coefficient: 407/27000 - 3*(47/1000) = -17/135
    ((407 / 27000 : Rat) - 3 * (47 / 1000) = -17 / 135) ∧
    -- Section 3 1/π^4 coefficient: -2752/84375 - 3*(-5504/253125) = 2752/84375
    ((-2752 / 84375 : Rat) - 3 * (-5504 / 253125) = 2752 / 84375) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind [Rat.div_def]

/-- **Vol 8I §4 (Strictly Decreasing Mean-Shift Cubic)**:
    For every `π ≥ 3` and every `a : Rat`, the derivative of the mean-shift cubic (4) satisfies
    `(-69/512 + 105/(1024 π^2)) - (40/(27 π^2))*a - (5/8)*a^2 < 0`. -/
theorem mean_shift_derivative_neg (pi a : Rat) (hpi : 3 ≤ pi) :
    (-69 / 512 : Rat) + 105 / (1024 * (pi * pi))
    - (40 / (27 * (pi * pi))) * a - (5 / 8) * (a * a) < 0 := by
  have hpi_pos : 0 < pi := by grind
  have hpi2_ge : (9 : Rat) ≤ pi * pi := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hpi (show (0 : Rat) ≤ 3 by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpi (Rat.le_of_lt hpi_pos)
    exact Rat.le_trans (show (9 : Rat) ≤ 3 * pi by grind) h2
  have hpi2_pos : 0 < pi * pi := by grind
  have hpi4_ge : (81 : Rat) ≤ pi * pi * pi * pi := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hpi2_ge (show (0 : Rat) ≤ 9 by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpi2_ge (Rat.le_of_lt hpi2_pos)
    have h3 := Rat.le_trans (show (81 : Rat) ≤ 9 * (pi * pi) by grind) h2
    grind
  have hinv2 : (pi * pi)⁻¹ ≤ (9 : Rat)⁻¹ := rat_inv_le_of_pos_le (by grind) hpi2_ge
  have hinv4 : (pi * pi * pi * pi)⁻¹ ≤ (81 : Rat)⁻¹ := rat_inv_le_of_pos_le (by grind) hpi4_ge
  -- Complete the square in `a`:
  -- -(5/8)*(a + 32/(27 π^2))^2 + (-69/512 + 105/(1024 π^2) + 640/(729 π^4))
  have hsq : 0 ≤ (a + 32 / (27 * (pi * pi))) * (a + 32 / (27 * (pi * pi))) := rat_sq_nonneg _
  have hrew :
      (-69 / 512 : Rat) + 105 / (1024 * (pi * pi))
      - (40 / (27 * (pi * pi))) * a - (5 / 8) * (a * a)
      = (-69 / 512 : Rat) + (105 / 1024 : Rat) * (pi * pi)⁻¹
        + (640 / 729 : Rat) * (pi * pi * pi * pi)⁻¹
        - (5 / 8) * ((a + 32 / (27 * (pi * pi))) * (a + 32 / (27 * (pi * pi)))) := by
    rw [rat_div_mul_split 105 1024 (pi * pi) (by decide) (by grind),
        rat_div_mul_split 40 27 (pi * pi) (by decide) (by grind),
        rat_div_mul_split 32 27 (pi * pi) (by decide) (by grind)]
    have hp4 : (pi * pi * pi * pi)⁻¹ = (pi * pi)⁻¹ * (pi * pi)⁻¹ := by
      have h1 : (pi * pi * pi * pi) * ((pi * pi)⁻¹ * (pi * pi)⁻¹) = 1 := by
        have hc := Rat.mul_inv_cancel (pi * pi) (by grind)
        calc (pi * pi * pi * pi) * ((pi * pi)⁻¹ * (pi * pi)⁻¹)
            = ((pi * pi) * (pi * pi)⁻¹) * ((pi * pi) * (pi * pi)⁻¹) := by grind
          _ = 1 * 1 := by rw [hc]
          _ = 1 := by grind
      have h2 := Rat.inv_mul_cancel (pi * pi * pi * pi) (by grind)
      calc (pi * pi * pi * pi)⁻¹ = (pi * pi * pi * pi)⁻¹ * 1 := by grind
        _ = (pi * pi * pi * pi)⁻¹ * ((pi * pi * pi * pi) * ((pi * pi)⁻¹ * (pi * pi)⁻¹)) := by rw [← h1]
        _ = ((pi * pi * pi * pi)⁻¹ * (pi * pi * pi * pi)) * ((pi * pi)⁻¹ * (pi * pi)⁻¹) := by grind
        _ = 1 * ((pi * pi)⁻¹ * (pi * pi)⁻¹) := by rw [h2]
        _ = (pi * pi)⁻¹ * (pi * pi)⁻¹ := by grind
    rw [hp4]
    grind [Rat.div_def]
  rw [hrew]
  have t1 := Rat.mul_le_mul_of_nonneg_left hinv2 (show 0 ≤ (105 / 1024 : Rat) by grind [Rat.div_def])
  have t2 := Rat.mul_le_mul_of_nonneg_left hinv4 (show 0 ≤ (640 / 729 : Rat) by grind [Rat.div_def])
  have hmax_neg :
      (-69 / 512 : Rat) + (105 / 1024 : Rat) * (9 : Rat)⁻¹ + (640 / 729 : Rat) * (81 : Rat)⁻¹ < 0 := by
    grind [Rat.div_def]
  grind [Rat.div_def]

#print axioms top_frequency_exact_bracket
#print axioms top_frequency_two_routes_agree
#print axioms mean_shift_derivative_neg

end ConstrainedZeta.Vol08.TopFrequencyExact
