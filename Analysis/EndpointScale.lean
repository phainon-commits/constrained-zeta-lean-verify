import Analysis.EndpointEnvelope
import Analysis.EndpointIntegral
import Analysis.EndpointExpMoments

/-! Convert the endpoint integral to an integral on [0,1] and bound it by
explicit exponential moments. The power d corresponds to dimension d+1. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Real
noncomputable section

def scaledIntegrand (n s d : ℕ) (δ B u y : ℝ) : ℝ :=
  y^d * ((1-δ*y/B)^s * (4 * endpoint n δ B (δ*y) * exp (-(2*u))))

def scaledIntegral (n s d : ℕ) (δ B u : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, scaledIntegrand n s d δ B u y

theorem scaledIntegral_eq (n s d : ℕ) (δ B L u : ℝ) :
    4 * exp (-(2*u)) * model n s (d+1) L δ B =
    ((d:ℝ)+1) * (δ/L)^(d+1) * scaledIntegral n s d δ B u := by
  let f (x : ℝ) := endpoint n δ B x * (1-x/B)^s * density (d+1) L x
  have h : δ * (∫ y in (0:ℝ)..1, f (δ*y)) = model n s (d+1) L δ B := by
    change δ * (∫ y in (0:ℝ)..1, f (δ*y)) = (∫ x in (0:ℝ)..δ, f x)
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) f δ)
  rw [← h, scaledIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [scaledIntegrand, f, density, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, mul_pow]
  ring

variable {n s d : ℕ} {δ B a y u : ℝ}

theorem scaledIntegrand_bounds (n s d : ℕ) (hδ : 0 ≤ δ) (hB : δ < B)
    (ha : a = √(δ/B)) (ha' : a ≤ 1/2) (hu : u = n*a) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (1-δ/B)^s * exp (-(2*n*a^2)) *
        (y^d * exp (-(u*y)) - u * (y^(d+2) * exp (-(u*y)))) ≤
      scaledIntegrand n s d δ B u y ∧
    scaledIntegrand n s d δ B u y ≤
      exp (6*n*a^2) * (y^d * exp (-(u*y))) + 3 * exp (-(2*u)) := by
  have hp := hδ.trans_lt hB
  have hv : δ*y ≤ δ := mul_le_of_le_one_right hδ hy.2
  have hc : 0 ≤ 1-δ/B := sub_nonneg.mpr ((div_le_one hp).mpr hB.le)
  have hle : 1-δ/B ≤ 1-δ*y/B := sub_le_sub_left (div_le_div_of_nonneg_right hv hp.le) _
  have hlo := pow_le_pow_left₀ hc hle s
  have hhi : (1-δ*y/B)^s ≤ 1 :=
    pow_le_one₀ (hc.trans hle) (sub_le_self _ (div_nonneg (mul_nonneg hδ hy.1) hp.le))
  have hn := endpoint_nonneg n hB
    (show δ*y ∈ Set.Icc (0:ℝ) B from ⟨mul_nonneg hδ hy.1, hv.trans hB.le⟩)
  have hw : 0 ≤ 4 * endpoint n δ B (δ*y) * exp (-(2*u)) := by positivity
  have ht := envelope n hδ hB ha ha' hy.1 hy.2
  rw [mul_assoc (2:ℝ) n a, ← hu] at ht
  have hd := pow_nonneg hy.1 d
  constructor
  · calc
      _ = y^d * ((1-δ/B)^s * (exp (-(2*n*a^2)) * exp (-(u*y)) * (1-u*y^2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ht.1 (pow_nonneg hc s)).trans
          (mul_le_mul_of_nonneg_right hlo hw)) hd
  · unfold scaledIntegrand
    calc
      _ ≤ y^d * (exp (6*n*a^2) * exp (-(u*y)) + 3 * exp (-(2*u))) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hw hhi).trans ht.2) hd
      _ ≤ _ := by
        rw [mul_add, mul_left_comm (y^d)]
        exact add_le_add_right (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hy.1 hy.2)) _

theorem scaledIntegral_bounds (n s d : ℕ) (hδ : 0 ≤ δ) (hB : δ < B)
    (ha : a = √(δ/B)) (ha' : a ≤ 1/2) (hu : u = n*a) :
    (1-δ/B)^s * exp (-(2*n*a^2)) *
        (expMoment d u - u * expMoment (d+2) u) ≤
      scaledIntegral n s d δ B u ∧
    scaledIntegral n s d δ B u ≤
      exp (6*n*a^2) * expMoment d u + 3 * exp (-(2*u)) := by
  let f (i : ℕ) (y : ℝ) := y^i * exp (-(u*y))
  have he (i : ℕ) : IntervalIntegrable (f i) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hi : IntervalIntegrable (scaledIntegrand n s d δ B u) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hc := continuous_endpoint n δ B
    unfold scaledIntegrand
    fun_prop
  have h1 := intervalIntegral.integral_mono_on zero_le_one
    (((he d).sub ((he (d+2)).const_mul u)).const_mul ((1-δ/B)^s * exp (-(2*n*a^2))))
    hi (fun _ hy => (scaledIntegrand_bounds n s d hδ hB ha ha' hu hy).1)
  have h2 := intervalIntegral.integral_mono_on zero_le_one hi
    (((he d).const_mul (exp (6*n*a^2))).add (intervalIntegrable_const (c := 3 * exp (-(2*u)))))
    (fun _ hy => (scaledIntegrand_bounds n s d hδ hB ha ha' hu hy).2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (he d)
    ((he (d+2)).const_mul u), intervalIntegral.integral_const_mul] at h1
  rw [intervalIntegral.integral_add ((he d).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h2
  simp only [smul_eq_mul, sub_zero, one_mul] at h2
  exact ⟨h1,h2⟩

end
end ConstrainedZeta.Hidden.Endpoint
