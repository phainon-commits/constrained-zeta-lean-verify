import Analysis.EndpointLaplace

/-! Volume II A §2.2. A uniform exponential penalty for an upper
endpoint below one. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real
noncomputable section
variable {z b B v L t a : ℝ} {d k : ℕ}

def cap (b : ℝ) := max 1 b * exp (-max 1 b)

theorem cap_pos (b : ℝ) : 0 < cap b :=
  mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (exp_pos _)

theorem cap_bound (hz : b ≤ z) : z * exp (-z) ≤ cap b := by
  have h := Real.add_one_le_exp (z - max 1 b)
  have h0 : z ≤ max 1 b * exp (z - max 1 b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (zero_le_one.trans (le_max_left _ _)))
    rcases le_total b 1 with hb|hb
    · rw [max_eq_left hb]
      linarith
    · rw [max_eq_right hb]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hz)]
  apply (mul_le_mul_of_nonneg_right h0 (exp_pos (-z)).le).trans_eq
  rw [mul_assoc, ← exp_add, show z-max 1 b + -z = -max 1 b by ring]
  rfl

theorem cap_continuous : Continuous cap := by unfold cap; fun_prop

theorem endpoint_penalty (hB : 0 < B) (hB' : B ≤ 1) (hv : (d:ℝ) ≤ v) :
    exp ((v-d)*(1-B)) ≤ (√B)^d * exp (2*v/√B-2*v) := by
  have hp := sqrt_pos.mpr hB
  have hu : √B ≤ 1 := by nlinarith [sq_sqrt hB.le]
  have hi : 1/√B - 1 ≥ 0 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by simpa using hu))
  have hx : 1-B ≤ 2*(1/√B - 1) := by
    have h1 : 1-√B ≤ 1/√B - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hp]
      nlinarith [sq_nonneg (1-√B)]
    nlinarith [sq_nonneg (1-√B),sq_sqrt hB.le]
  have hl := log_le_sub_one_of_pos (one_div_pos.mpr hp)
  rw [one_div,log_inv,← one_div] at hl
  rw [← exp_log (pow_pos hp d), ← exp_add, log_pow, exp_le_exp]
  rw [show 2*v/√B-2*v = 2*v*(1/√B-1) by ring]
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) hi]

theorem volume_loss (hL : 1 ≤ L) (hB : B ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ B)
    (d : ℕ) : 1-((B-a)/L)^d ≤ 1-1/L^d + d*(1-B+a) := by
  have hp := zero_lt_one.trans_le hL
  have hb := one_add_mul_le_pow (a := B-a-1) (by linarith : (-2:ℝ) ≤ B-a-1) d
  rw [show 1 + (B-a-1) = B-a by ring] at hb
  have hm : 1 ≤ L^d := one_le_pow₀ hL
  have he : (0:ℝ) ≤ d*(1-B+a) := mul_nonneg (by positivity) (by linarith)
  rw [div_pow]
  have h1 : (1-(B-a)^d)/L^d ≤ d*(1-B+a) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_mul_of_one_le_right he hm]
  rw [sub_div] at h1
  linarith

def allowance (d : ℕ) (L v a b : ℝ) (k : ℕ) : ℝ :=
  (1-1/L^d) + d/(v-d)*cap b + (d*a+1/k) + exp (-((v-d)/2))

theorem allowance_bound (hL : 1 ≤ L) (hv : (d:ℝ) < v) (ha : 0 ≤ a)
    (ha' : a ≤ 1/2) (hB : 1/2 ≤ B) (hB' : B ≤ 1)
    (hb : B = 1/2 ∨ b ≤ (v-d)*(1-B))
    {m : ℝ} (hm : m ≤ if B=1/2 then (1:ℝ) else 1-((B-a)/L)^d+1/k) :
    m * exp (-((v-d)*(1-B))) ≤ allowance d L v a b k := by
  have hp := sub_pos.mpr hv
  have hbase : 0 ≤ 1-1/L^d := sub_nonneg.mpr (one_div_le_one_div_of_le
    zero_lt_one (one_le_pow₀ hL) |>.trans_eq (by norm_num))
  have hc : 0 ≤ d/(v-d)*cap b :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) (cap_pos b).le
  have he : 0 ≤ (d:ℝ)*a+1/k := by positivity
  unfold allowance
  split at hm
  · rename_i h
    rw [h, show (v-d)*(1-1/2) = (v-d)/2 by ring]
    exact (mul_le_of_le_one_left (exp_pos _).le hm).trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg hbase hc) he))
  · rename_i h
    let z := (v-d)*(1-B)
    have hz : 0 ≤ z := mul_nonneg hp.le (sub_nonneg.mpr hB')
    have hsmall : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
    have hpeak := cap_bound (hb.resolve_left h)
    have hvol := volume_loss hL hB' ha (ha'.trans hB) d
    have hterm : (d:ℝ)/(v-d)*z = d*(1-B) := by unfold z; field_simp
    have hs := mul_le_mul_of_nonneg_left hpeak (show (0:ℝ) ≤ d/(v-d) by positivity)
    change ↑d / (v-↑d) * (z * exp (-z)) ≤ _ at hs
    rw [← mul_assoc, hterm] at hs
    have hm' : m ≤ (1-1/L^d + (d*a+1/k)) + d*(1-B) := by linarith
    apply (mul_le_mul_of_nonneg_right hm' (exp_pos (-z)).le).trans
    rw [add_mul]
    linarith [mul_le_of_le_one_right (add_nonneg hbase he) hsmall, exp_pos (-((v-d)/2))]

end
end ConstrainedZeta.Hidden.Endpoint
