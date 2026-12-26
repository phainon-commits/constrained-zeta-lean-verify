import Analysis.UpperPenalty
import Analysis.UpperProfile
import Analysis.UpperOrders

/-! A uniform version of (3) and the strict separation needed for (4). -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

def predicted (d k : ℕ) (L v B : ℝ) : ℝ :=
  (d.factorial:ℝ)/(4*L^d)*(√(B*(v/k)^2)/k)^d * exp (2*v/√B)

def relative (d k : ℕ) (L v B : ℝ) : ℝ :=
  model (lead k) (2*cut k) d L ((v/k)^2) B / predicted d k L v B

theorem predicted_factor {d k : ℕ} {v L B : ℝ} (hk : 0 < k) (hv : 0 < v) (hb : 0 < B) :
    predicted d k L v B = center d L v k * (√B)^d * exp (2*v/√B-2*v) := by
  rw [predicted, center, sqrt_mul hb.le, sqrt_sq (by positivity), exp_sub]
  have he : (√B * (v/k) / k) = v / (k:ℝ)^2 * √B := by ring
  rw [he, mul_pow]
  field_simp

theorem relative_le {d k : ℕ} {v L B : ℝ}
    (hk : 0 < k) (hv : (d:ℝ) < v) (hb : 0 < B) (hb' : B ≤ 1) (hL : 0 < L)
    (hr : 0 < relative d k L v B) :
    center d L v k * relative d k L v B ≤
      model (lead k) (2*cut k) d L ((v/k)^2) B * exp (-((v-d)*(1-B))) := by
  have hv' := (Nat.cast_nonneg d : (0:ℝ) ≤ d).trans_lt hv
  have hc : 0 ≤ center d L v k := by unfold center; positivity
  have hp : 0 < predicted d k L v B := by unfold predicted; positivity
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ center d L v k * relative d k L v B * ((√B)^d * exp (2*v/√B-2*v)) :=
      mul_le_mul_of_nonneg_left (endpoint_penalty hb hb' hv.le) (mul_nonneg hc hr.le)
    _ = relative d k L v B * predicted d k L v B := by rw [predicted_factor hk hv' hb]; ring
    _ = _ := div_mul_cancel₀ _ hp.ne'

theorem eventually_uniform_half {P : ℕ → ℝ → Prop}
    (h : ∀ B : ℕ → ℝ, (∀ i, B i ∈ Set.Icc (1/2:ℝ) 1) → ∀ᶠ i in atTop, P i (B i)) :
    ∀ᶠ i in atTop, ∀ b ∈ Set.Icc (1/2:ℝ) 1, P i b := by
  classical
  have hx (i : ℕ) : ∃ b ∈ Set.Icc (1/2:ℝ) 1,
      P i b → ∀ c ∈ Set.Icc (1/2:ℝ) 1, P i c := by
    by_cases hi : ∀ c ∈ Set.Icc (1/2:ℝ) 1, P i c
    · exact ⟨1,by constructor <;> norm_num,fun _ => hi⟩
    push Not at hi
    obtain ⟨b,hb,hp⟩ := hi
    exact ⟨b,hb,fun hc => (hp hc).elim⟩
  choose B hB hp using hx
  exact (h B hB).mono fun i hi => hp i hi

theorem relative_limit {d : ℕ} (hd : 0 < d) (q : ℕ) (c : ℝ) {L : ℝ} (hL : 0 < L)
    {B : ℕ → ℝ} (hb : ∀ i, B i ∈ Set.Icc (1/2:ℝ) 1) :
    Tendsto (fun k => relative d k L (profile d q c k) (B k)) atTop (𝓝 1) := by
  refine endpoint_asymptotic (n := lead) (s := fun i => 2 * cut i)
    (C := 1) (v := profile d q c) (B := B) (b := 1/2) (M := 1) (c := d/2)
    (D := 2*(d:ℝ)) (L := fun _ => L) hd (by norm_num) (by positivity) ?_
    (Eventually.of_forall fun _ => hL) ?_
  · filter_upwards [profile_bounds hd q c] with i hi using ⟨(hb i).1,(hb i).2,hi⟩
  · simpa only [one_mul] using upper_orders

theorem strict_barrier {d q : ℕ} {L H ε : ℝ} {b : ℕ → ℝ}
    (hd : 0 < d) (hL : 0 < L) (hH : 0 < H) (hε : 0 < ε)
    (hc : Tendsto (fun k : ℕ => log k ^ q *
      allowance d L (profile d q (profileConstant d L H + ε) k) (edge k) (b k) k)
      atTop (𝓝 H)) :
    ∀ᶠ k in atTop, ∀ B ∈ Set.Icc (1/2:ℝ) 1,
      let v := profile d q (profileConstant d L H + ε) k
      0 < relative d k L v B ∧
        allowance d L v (edge k) (b k) k < center d L v k * relative d k L v B := by
  apply eventually_uniform_half
  intro B hB
  have hr := relative_limit hd q (profileConstant d L H + ε) hL hB
  have hl := (center_limit_eq hd hL hH q ε).mul hr
  rw [mul_one] at hl
  have ht : H < H * exp (2*ε) := lt_mul_of_one_lt_right hH (one_lt_exp_iff.mpr (by positivity))
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one), hc.eventually_lt hl ht,
    eventually_gt_atTop 1] with i hi hi' hi1
  have hp := log_pos (show 1 < (i:ℝ) by exact_mod_cast hi1)
  rw [mul_assoc] at hi'
  exact ⟨hi,(mul_lt_mul_iff_right₀ (pow_pos hp q)).mp hi'⟩

end
end ConstrainedZeta.Hidden.Endpoint
