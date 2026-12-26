import Analysis.EndpointLayer

/-! Volume II A §4. Scales and omission probabilities for the A6 certificate. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open scoped Real

noncomputable section

def level (h : ℝ) (j : ℕ) : ℝ :=
  h / (2 : ℝ) ^ (j + 1)

def quota (H : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) / (2 * H)

def draws (H d : ℝ) : ℕ :=
  ⌈2 * (d + 1) * Real.log 2 * H⌉₊

/-- The contribution of level j to the estimate of the missed average. -/
theorem level_loss {A L d h H : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hd : 0 < d)
    (hh : 0 < h) (hH : 1 ≤ H) (he : H = A * L ^ d * h ^ (-d)) (j : ℕ) :
    A * (level h j / L) ^ (-d) * Real.exp (-(draws H d : ℝ) * quota H j) ≤
      H / (2 : ℝ) ^ (j + 1) := by
  let P := (2 : ℝ) ^ (j + 1)
  have hP : 0 < P := by positivity
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hq : 0 ≤ quota H j := by unfold quota; positivity
  have hlog : Real.log P = Real.log 2 * ((j : ℝ) + 1) := by
    simp only [P, Real.log_pow, Nat.cast_add, Nat.cast_one, mul_comm]
  have hexp : Real.exp (-(draws H d : ℝ) * quota H j) ≤ P ^ (-(d + 1)) := by
    rw [Real.rpow_def_of_pos hP]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(2 * (d + 1) * Real.log 2 * H) * quota H j :=
        mul_le_mul_of_nonneg_right (neg_le_neg (Nat.le_ceil _)) hq
      _ = _ := by
        rw [hlog]
        unfold quota
        field_simp [hHp.ne']
  have hcover : A * (level h j / L) ^ (-d) = H * P ^ d := by
    change A * (h / P / L) ^ (-d) = H * P ^ d
    rw [Real.div_rpow (div_nonneg hh.le hP.le) hLp.le,
      Real.div_rpow hh.le hP.le, Real.rpow_neg hP.le, Real.rpow_neg hLp.le, he]
    have hpw : 0 < P ^ d := Real.rpow_pos_of_pos hP d
    have hLw : 0 < L ^ d := Real.rpow_pos_of_pos hLp d
    field_simp [hpw.ne', hLw.ne']
  calc
    _ ≤ A * (level h j / L) ^ (-d) * P ^ (-(d + 1)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg (zero_le_one.trans hA)
        (Real.rpow_nonneg (div_nonneg (div_nonneg hh.le hP.le) hLp.le) _))
    _ = H / P := by
      rw [hcover, mul_assoc, ← Real.rpow_add hP, show d + -(d + 1) = -1 by ring,
        Real.rpow_neg_one, div_eq_mul_inv]

/-- The deterministic and random parts together fit the size budget. -/
theorem draws_budget {H d : ℝ} (hH : 1 ≤ H) (hd : 0 < d) :
    2 * H + (draws H d : ℝ) ≤ (3 + 2 * (d + 1) * Real.log 2) * H := by
  have hl : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hceil : (draws H d : ℝ) < 2 * (d + 1) * Real.log 2 * H + 1 := by
    unfold draws
    exact Nat.ceil_lt_add_one (by positivity)
  linarith

/-- The chosen scale, its covering bound and its explicit dependence on the gap. -/
theorem scale_facts {A L d Δ : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hd : 0 < d)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    let h := (A * L ^ d * Δ) ^ (1 / (d + 1))
    let H := h / Δ
    0 < h ∧ 1 ≤ H ∧ H = A * L ^ d * h ^ (-d) ∧
      H = (A * L ^ d) ^ (1 / (d + 1)) * Δ ^ (-d / (d + 1)) := by
  let M := A * L ^ d
  let p := 1 / (d + 1)
  let h := (M * Δ) ^ p
  let H := h / Δ
  change 0 < h ∧ 1 ≤ H ∧ H = M * h ^ (-d) ∧ H = M ^ p * Δ ^ (-d / (d + 1))
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hL hd.le)
  have hMp : 0 < M := zero_lt_one.trans_le hM1
  have hp : 0 < p := by unfold p; positivity
  have hd1 : 0 < d + 1 := by positivity
  have hh : 0 < h := Real.rpow_pos_of_pos (mul_pos hMp hΔ) p
  have hform : H = M ^ p * Δ ^ (-d / (d + 1)) := calc
    H = (M ^ p * Δ ^ p) / Δ := by unfold H h; rw [Real.mul_rpow hMp.le hΔ.le]
    _ = M ^ p * Δ ^ (p - 1) := by rw [Real.rpow_sub hΔ, Real.rpow_one]; ring
    _ = _ := by
      have hexp : p - 1 = -d / (d + 1) := by unfold p; field_simp [hd1.ne']; ring
      rw [hexp]
  have hH1 : 1 ≤ H := by
    rw [hform]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hp.le)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hΔ hΔ1 (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hd.le) hd1.le))
  have hpow : h ^ (d + 1) = M * Δ := by
    unfold h
    rw [← Real.rpow_mul (mul_nonneg hMp.le hΔ.le),
      show p * (d + 1) = 1 by unfold p; field_simp [hd1.ne'], Real.rpow_one]
  have hcover : H = M * h ^ (-d) := calc
    H = h / Δ := rfl
    _ = M / h ^ d := by
      apply (div_eq_div_iff hΔ.ne' (Real.rpow_pos_of_pos hh d).ne').mpr
      rw [show h * h ^ d = h ^ (d + 1) by rw [Real.rpow_add hh, Real.rpow_one, mul_comm], hpow]
    _ = _ := by rw [Real.rpow_neg hh.le, div_eq_mul_inv]
  exact ⟨hh, hH1, hcover, hform⟩

end

end ConstrainedZeta.Hidden.Endpoint
