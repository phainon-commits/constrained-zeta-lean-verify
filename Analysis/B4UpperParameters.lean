import Analysis.ContinuousHidden

/-! Choice of grid scale and number of selections for Volume 2B, B4. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open Real
noncomputable section

/-- A mesh below h/log(1/h) and a selection budget with the sharp leading term. -/
theorem b4_upper_parameters (d : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      let η := 1 / log (1/h)
      ∃ q n : ℕ, 0 < q ∧ η < 1 ∧ 1 / (q : ℝ) < η * h ∧
        (2 * (1 - η))⁻¹ ^ n * ((q : ℝ) + 1) ^ d < 1 ∧
        (n : ℝ) ≤ (d : ℝ) * log (1/h) / log 2 + C * log (log (1/h)) := by
  let L := log 2
  have hL : 0 < L := log_pos (by norm_num)
  let K := (d : ℝ) * (1 + log 3 + 2 / L)
  have hlog3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K / (L/2) + 1, exp (-max (exp 1) (4/L)), by positivity, exp_pos _, ?_⟩
  intro h hh hδ
  dsimp only
  let T := log (1/h)
  let η := 1/T
  let β := log (2 * (1 - η))
  have hT : T = -log h := by
    dsimp [T]
    rw [one_div, log_inv]
  have hTmin : max (exp 1) (4/L) ≤ T := by
    have hlog := log_lt_log hh hδ
    rw [log_exp] at hlog
    rw [hT]
    linarith
  have hTe : exp 1 ≤ T := (le_max_left _ _).trans hTmin
  have hTlarge : 4/L ≤ T := (le_max_right _ _).trans hTmin
  have hlogT : 1 ≤ log T := by simpa only [log_exp] using log_le_log (exp_pos _) hTe
  have hTtwo : 2 ≤ T := by
    have ht := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hTp : 0 < T := by linarith
  have hηp : 0 < η := one_div_pos.mpr hTp
  have hηhalf : η ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTtwo
  have hη : η < 1 := by linarith
  have hηT : η * T = 1 := div_mul_cancel₀ _ hTp.ne'
  have hηL : 2 * η ≤ L / 2 := by
    have ht := (div_le_iff₀ hL).mp hTlarge
    apply (le_of_mul_le_mul_right _ hTp)
    rw [mul_assoc, hηT, mul_one]
    linarith
  have hh₁ : h < 1 := by
    have ht : log h < 0 := by linarith [hTtwo, hT]
    by_contra! he
    exact (not_lt.mpr (log_nonneg he)) ht
  have hβdiff : L - 2 * η ≤ β := by
    have hs : 0 < 1 - η := sub_pos.mpr hη
    have hinv : (1 - η)⁻¹ - 1 ≤ 2 * η := by
      rw [← one_div, sub_le_iff_le_add, div_le_iff₀ hs]
      nlinarith only [mul_nonneg hηp.le (show 0 ≤ 1 - 2 * η by linarith)]
    have hlog := (log_le_sub_one_of_pos (inv_pos.mpr hs)).trans hinv
    rw [log_inv] at hlog
    dsimp [β, L]
    rw [log_mul (by norm_num) hs.ne']
    linarith
  have hβhalf : L/2 ≤ β := by linarith
  have hβp : 0 < β := by linarith
  let q := ⌊T/h⌋₊ + 1
  have hq : 0 < q := by simp [q]
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqhi : (q : ℝ) + 1 ≤ 3 * (T/h) := by
    have hf := Nat.floor_le (div_nonneg hTp.le hh.le)
    have hdiv : 1 ≤ T/h := by
      apply (le_div_iff₀ hh).mpr
      linarith
    dsimp [q]
    push_cast
    linarith
  have hmesh : 1 / (q : ℝ) < η * h := by
    have hf : T/h < (q : ℝ) := by
      simpa only [q, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T/h)
    have hprod := (div_lt_iff₀ hh).mp hf
    apply (div_lt_iff₀ hqr).mpr
    calc
      1 = η * T := hηT.symm
      _ < η * ((q : ℝ) * h) := mul_lt_mul_of_pos_left hprod hηp
      _ = _ := by ring
  have hqlog : log ((q : ℝ) + 1) ≤ T + log T + log 3 := by
    have ht := log_le_log (show 0 < (q : ℝ) + 1 by positivity) hqhi
    rw [log_mul (by norm_num) (div_pos hTp hh).ne', log_div hTp.ne' hh.ne'] at ht
    linarith [hT]
  let A := (d : ℝ) * log ((q : ℝ) + 1)
  let B := (d : ℝ) * T / L
  have hA : 0 ≤ A := by
    have ht : 0 ≤ log ((q : ℝ) + 1) := log_nonneg (by linarith)
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLB : L * B = (d : ℝ) * T := by
    unfold B
    field_simp
  have hηB : η * B = (d : ℝ) / L := by
    unfold B
    calc
      η * ((d : ℝ) * T / L) = (d : ℝ) * (η * T) / L := by ring
      _ = _ := by rw [hηT, mul_one]
  have hβB : (d : ℝ) * T - 2 * ((d : ℝ) / L) ≤ β * B := by
    have ht := mul_le_mul_of_nonneg_right hβdiff hB
    rwa [sub_mul, mul_assoc, hLB, hηB] at ht
  have hAB : A ≤ β * B + K * log T := by
    have hd : 0 ≤ (d : ℝ) := by positivity
    have ht := mul_le_mul_of_nonneg_left hqlog hd
    have hcoeff : 0 ≤ (d : ℝ) * log 3 + 2 * ((d : ℝ) / L) := by positivity
    have hc := mul_le_mul_of_nonneg_left hlogT hcoeff
    have hterm : 2 * ((d : ℝ) / L) = (d : ℝ) * (2/L) := by ring
    rw [hterm] at hβB hc
    dsimp only [A, K]
    nlinarith only [ht, hβB, hc]
  have hdiv : A / β ≤ B + K / (L/2) * log T := by
    have hcomp : K * log T / β ≤ K * log T / (L/2) :=
      div_le_div_of_nonneg_left (mul_nonneg hK (by linarith)) (by positivity) hβhalf
    have hb : A / β ≤ B + K * log T / β := by
      apply (div_le_iff₀ hβp).mpr
      calc
        A ≤ β * B + K * log T := hAB
        _ = (B + K * log T / β) * β := by field_simp
    calc
      A / β ≤ B + K * log T / β := hb
      _ ≤ B + K * log T / (L/2) := by gcongr
      _ = _ := by ring
  let n := ⌊A/β⌋₊ + 1
  have hnlo : A/β < (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (A/β)
  have hnhi : (n : ℝ) ≤ A/β + 1 := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using
      add_le_add_left (Nat.floor_le (div_nonneg hA hβp.le)) (1 : ℝ)
  have hpow : (2 * (1 - η))⁻¹ ^ n * ((q : ℝ) + 1) ^ d < 1 := by
    have hp : 0 < (2 * (1 - η))⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hη))
    have hq1 : 0 < (q : ℝ) + 1 := by positivity
    have hprod := mul_pos (pow_pos hp n) (pow_pos hq1 d)
    apply (log_lt_log_iff hprod one_pos).mp
    rw [log_one, log_mul (pow_pos hp n).ne' (pow_pos hq1 d).ne', log_pow, log_pow, log_inv]
    have ht := (div_lt_iff₀ hβp).mp hnlo
    change (n : ℝ) * (-β) + A < 0
    linarith
  refine ⟨q,n,hq,hη,hmesh,hpow,?_⟩
  change (n : ℝ) ≤ B + (K / (L/2) + 1) * log T
  linarith [hnhi, hdiv, hlogT, add_mul (K / (L/2)) 1 (log T)]

end
end ConstrainedZeta.Hidden
