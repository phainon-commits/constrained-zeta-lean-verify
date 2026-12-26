import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Volume 2B §2. Choose the certificate length used in the finite sampling bound. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open Filter Real
noncomputable section

private theorem sample_index_real (p r : ℕ) (hp : 1 ≤ p) :
    ∀ᶠ m : ℝ in atTop, ∃ n : ℕ,
      2 * r ≤ n ∧ 4 * (n : ℝ)^2 ≤ m / 2 ∧
      m^n < exp (m^p / (2 * 2^n)) ∧
      (p : ℝ) * log m / log 2 - 4 * log (log m) / log 2 ≤ (n : ℝ) := by
  let A : ℝ := (p : ℝ) / log 2
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hA : 0 < A := div_pos (by linarith) hlog2
  have hcoef : (0 : ℝ) < 1 / (8 * A^2) := by positivity
  have hsmall := (isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).bound
    (show (0 : ℝ) < 1 / 6 by norm_num)
  have hsquare := (isLittleO_pow_log_id_atTop (n := 2)).bound hcoef
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop (4 * (r : ℝ) * log 2),
    tendsto_log_atTop.eventually_gt_atTop (2 * A),
    hsmall, hsquare] with m hm hx2 hxr hxA hsmallm hsqm
  let x := log m
  have hm0 : 0 < m := by linarith
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hlogx : log 2 ≤ log x := log_le_log (by norm_num) hx2
  have hy : 0 ≤ log x := hlog2.le.trans hlogx
  have hsmall' : log x ≤ (1 / 6 : ℝ) * x := by
    change ‖log x‖ ≤ (1 / 6 : ℝ) * ‖x‖ at hsmallm
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy, abs_of_pos hx] using hsmallm
  have hsq' : x^2 ≤ (1 / (8 * A^2)) * m := by
    change ‖x^2‖ ≤ (1 / (8 * A^2)) * ‖m‖ at hsqm
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_of_pos hm0] using hsqm
  let t := ((p : ℝ) * x - 3 * log x) / log 2
  let n := ⌊t⌋₊
  have hpx : x ≤ (p : ℝ) * x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp' hx.le
  have ht_low : x / (2 * log 2) ≤ t := by
    show x / (2 * log 2) ≤ ((p : ℝ) * x - 3 * log x) / log 2
    rw [mul_comm 2, div_mul_eq_div_div]
    apply (le_div_iff₀ hlog2).2
    calc
      (x / log 2 / 2) * log 2 = x / 2 := by field_simp
      _ ≤ (p : ℝ) * x - 3 * log x := by linarith
  have ht : 0 ≤ t := (by positivity : 0 ≤ x / (2 * log 2)).trans ht_low
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hnt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnA : (n : ℝ) ≤ A * x := hn.trans (by
    dsimp [A, t]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hlog2.le)
  have hn_floor : 2 * r ≤ n := by
    apply Nat.le_floor
    push_cast
    exact ((le_div_iff₀ (by positivity : 0 < 2 * log 2)).2 (by
      calc
        (2 * (r : ℝ)) * (2 * log 2) = 4 * (r : ℝ) * log 2 := by ring
        _ ≤ x := hxr)).trans ht_low
  have hn_sq : 4 * (n : ℝ)^2 ≤ m / 2 := by
    calc
      _ ≤ 4 * (A * x)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnA _) (by norm_num)
      _ = (4 * A^2) * x^2 := by ring
      _ ≤ (4 * A^2) * ((1 / (8 * A^2)) * m) :=
        mul_le_mul_of_nonneg_left hsq' (by positivity)
      _ = m / 2 := by field_simp; norm_num
  have hn_exp : (2 : ℝ)^n ≤ m^p / x^3 := by
    calc
      _ = exp ((n : ℝ) * log 2) := by
        rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ exp ((p : ℝ) * x - 3 * log x) := by
        apply exp_le_exp.mpr
        exact (le_div_iff₀ hlog2).1 hn
      _ = _ := by
        have he3 : exp (3 * log x) = x^3 := by
          simpa only [Nat.cast_ofNat, exp_log hx] using (exp_nat_mul (log x) 3)
        rw [exp_sub, exp_nat_mul x p, he3]
        rw [show x = log m from rfl, exp_log hm0]
  have hn_prob : m^n < exp (m^p / (2 * 2^n)) := by
    apply (log_lt_iff_lt_exp (pow_pos hm0 _)).1
    rw [log_pow]
    change (n : ℝ) * x < m^p / (2 * 2^n)
    calc
      _ ≤ (A * x) * x := mul_le_mul_of_nonneg_right hnA hx.le
      _ < x^3 / 2 := by
        nlinarith [mul_pos (sub_pos.mpr hxA) (sq_pos_of_pos hx)]
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * 2^n)).2
        have h := (le_div_iff₀ (by positivity : 0 < x^3)).1 hn_exp
        calc
          x^3 / 2 * (2 * 2^n) = 2^n * x^3 := by ring
          _ ≤ _ := h
  refine ⟨n, hn_floor, hn_sq, hn_prob, ?_⟩
  change (p : ℝ) * x / log 2 - 4 * log x / log 2 ≤ n
  have hdiv : (1 : ℝ) ≤ log x / log 2 := (le_div_iff₀ hlog2).2 (by simpa using hlogx)
  dsimp [t] at hnt
  rw [sub_div, mul_div_assoc (3 : ℝ)] at hnt
  rw [mul_div_assoc (4 : ℝ)]
  linarith

/-- The integer sample size `(2*b)^p` permits a hitting-set lower bound within
the stated log-log error of the leading term. -/
theorem sample_index (p r : ℕ) (hp : 1 ≤ p) :
    ∀ᶠ b : ℕ in atTop, ∃ n : ℕ, 2*r ≤ n ∧ 4*n^2 ≤ b ∧
      ((2*b : ℕ) : ℝ)^n < exp ((((2*b)^p : ℕ) : ℝ) / (2 * 2^n)) ∧
      (p : ℝ) * log (2 * (b : ℝ)) / log 2 -
        4 * log (log (2 * (b : ℝ))) / log 2 ≤ (n : ℝ) := by
  have ht : Tendsto (fun b : ℕ => 2 * (b : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (sample_index_real p r hp)] with b hb
  obtain ⟨n, hr, hn, hprob, hlow⟩ := hb
  refine ⟨n, hr, ?_, ?_, hlow⟩
  · exact_mod_cast (show (4 : ℝ) * (n : ℝ)^2 ≤ (b : ℝ) by linarith)
  · simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hprob

end
end ConstrainedZeta.Hidden
