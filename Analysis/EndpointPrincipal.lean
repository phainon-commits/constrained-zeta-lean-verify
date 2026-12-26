import Analysis.EndpointScaleLimit

/-! Relative error form of the endpoint integral. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Topology Real
noncomputable section

def principal (k d : ℕ) (δ B L : ℝ) :=
  (d.factorial:ℝ) / (4 * L^d) * (√(B*δ)/k)^d * exp (2*k*√(δ/B))

theorem ratio_factor (k n s d : ℕ) {δ B L a u : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (hB : 0 < B) (hL : 0 < L)
    (ha : a = √(δ/B)) (hu : 0 < u) :
    model n s (d+1) L δ B / principal k (d+1) δ B L =
      (u^(d+1) * scaledIntegral n s d δ B u / (d.factorial:ℝ)) *
      ((k:ℝ)*a/u)^(d+1) * exp (2*(u-k*a)) := by
  have hd : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hp : 0 < √(B*δ) := by positivity
  have hw : a * √(B*δ) = δ := by
    rw [ha, ← sqrt_mul (by positivity), div_mul_eq_mul_div, show δ*(B*δ)/B = δ^2 by field_simp,
      sqrt_sq hδ.le]
  have h := scaledIntegral_eq n s d δ B L u
  rw [exp_neg] at h
  have hm : model n s (d+1) L δ B =
      ((d:ℝ)+1) * (δ/L)^(d+1) * scaledIntegral n s d δ B u * exp (2*u) / 4 := by
    field_simp at h ⊢
    linarith
  rw [hm, principal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ← ha, mul_sub, exp_sub, ← mul_assoc (2:ℝ) k a]
  rw [show δ / L = a * √(B*δ) / L by rw [hw]]
  simp only [div_pow, mul_pow]
  field_simp

theorem model_ratio (d : ℕ) {n s : ℕ → ℕ} {δ B a u L : ℕ → ℝ}
    (hb : ∀ᶠ i in atTop, 0 < δ i ∧ δ i < B i ∧ 0 < L i ∧ a i = √(δ i/B i) ∧
      u i = (n i:ℝ)*a i)
    (ha : Tendsto a atTop (𝓝 0)) (hu : Tendsto u atTop atTop)
    (he : Tendsto (fun i => (n i:ℝ)*a i^2) atTop (𝓝 0))
    (hs : Tendsto (fun i => (s i:ℝ)*a i^2) atTop (𝓝 0))
    (her : Tendsto (fun i => u i - (i:ℝ)*a i) atTop (𝓝 0)) :
    Tendsto (fun i => model (n i) (s i) (d+1) (L i) (δ i) (B i) /
      principal i (d+1) (δ i) (B i) (L i)) atTop (𝓝 1) := by
  have hw := scaledIntegral_limit d (δ := δ) (B := B)
    (by
      filter_upwards [hb] with i hi
      exact ⟨hi.1.le,hi.2.1,hi.2.2.2⟩) ha hu he hs
  have hz := hw.div_const (d.factorial:ℝ)
  rw [div_self (by positivity : (d.factorial:ℝ) ≠ 0)] at hz
  have hv : Tendsto (fun i : ℕ => (i:ℝ)*a i/u i) atTop (𝓝 1) := by
    have hc := (tendsto_const_nhds (x := (1:ℝ))).sub (her.mul hu.inv_tendsto_atTop)
    rw [mul_zero, sub_zero] at hc
    apply hc.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Pi.inv_apply]
    field_simp
    ring
  have h := (hz.mul (hv.pow (d+1))).mul ((Real.continuous_exp.tendsto _).comp (her.const_mul 2))
  rw [one_pow, one_mul, mul_zero, exp_zero, mul_one] at h
  apply h.congr'
  filter_upwards [hb, hu.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with i hi hp hk
  exact (ratio_factor i (n i) (s i) d hk hi.1 (hi.1.trans hi.2.1) hi.2.2.1 hi.2.2.2.1 hp).symm

end
end ConstrainedZeta.Hidden.Endpoint
