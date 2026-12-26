import Analysis.LowerGap
import Analysis.LowerSqueeze

/-! Volume II A §§2.2–2.4. Exact two-term asymptotics with the constant term.
Each lower estimate produces an actual pair of functions on the same cube. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Filter Real Topology
noncomputable section

variable {d : ℕ} {L : NNReal} {M : ℕ → NNReal} {β : ℝ}

theorem A1_lower (hd : 0 < d) (hL : 1 < (L:ℝ)) :
    LowerLaw d 0 (fun _ => L) (fun _ => 1)
      (1/2 * log (4*((L:ℝ)^d-1) / ((d.factorial:ℝ)*(d:ℝ)^d))) := by
  have hp := zero_lt_one.trans hL
  have he : 4*((L:ℝ)^d-1) = 4*(L:ℝ)^d*(1-1/(L:ℝ)^d) := by field_simp
  rw [he]
  intro ε hε
  exact (A1_case hd hL hε).gap hd hp
    (Eventually.of_forall fun _ => ⟨zero_lt_one, (one_mul _).symm, (one_mul _).le⟩)

private theorem scaled_endpoint {t : ℝ} (ht : 0 < t) (v : ℝ) :
    0 < t ∧ t = t * 1 ∧ t * lowerB v t ≤ 1 := by
  refine ⟨ht,(mul_one _).symm,?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le).trans_eq (mul_div_cancel₀ _ ht.ne')

theorem A2_lower (hd : 0 < d) (hp : 0 < (L:ℝ)) (hL : (L:ℝ) ≤ 1) :
    LowerLaw d 1 (fun _ => L) (fun _ => (L:ℝ))
      (1/2 * log (4 / (exp 1 * (d.factorial:ℝ)*(d:ℝ)^d))) := by
  have he : 4 / (exp 1 * (d.factorial:ℝ)*(d:ℝ)^d) =
      4*(1:ℝ)^d*cap 0/((d.factorial:ℝ)*(d:ℝ)^d) := by
    simp only [cap, max_eq_left zero_le_one, exp_neg, one_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  intro ε hε
  exact (A2_case hd hp hL hε).gap hd zero_lt_one
    (Eventually.of_forall fun _ => scaled_endpoint hp _)

theorem A3_lower (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) :
    LowerLaw d 1 M (fun k => (M k:ℝ))
      (1/2 * log (4 * (max 1 β * exp (-max 1 β)) / ((d.factorial:ℝ)*(d:ℝ)^d))) := by
  have h : LowerLaw d 1 M (fun k => (M k:ℝ)) (profileConstant d 1 (cap β)) := by
    intro ε hε
    apply (A3_case hd hw hε).gap hd zero_lt_one
    filter_upwards [window_pos hd hw] with k hk using scaled_endpoint hk _
  simpa only [profileConstant,one_pow,mul_one,cap] using h

theorem A1 (hd : 0 < d) (hL : 1 < (L:ℝ)) :
    ExactLaw d 0 (fun _ => L) (fun _ => 1)
      (1/2 * log (4*((L:ℝ)^d-1) / ((d.factorial:ℝ)*(d:ℝ)^d))) :=
  exactLaw_of_bounds hd (Eventually.of_forall fun _ => zero_lt_one) (A1_upper hd hL) (A1_lower hd hL)

theorem A2 (hd : 0 < d) (hp : 0 < (L:ℝ)) (hL : (L:ℝ) ≤ 1) :
    ExactLaw d 1 (fun _ => L) (fun _ => (L:ℝ))
      (1/2 * log (4 / (exp 1 * (d.factorial:ℝ)*(d:ℝ)^d))) :=
  exactLaw_of_bounds hd (Eventually.of_forall fun _ => hp) (A2_upper hd hp hL) (A2_lower hd hp hL)

theorem A3 (hd : 0 < d)
    (hw : Tendsto (fun k : ℕ => (d:ℝ)*log (k:ℝ)*((M k:ℝ)-1)) atTop (𝓝 β)) :
    ExactLaw d 1 M (fun k => (M k:ℝ))
      (1/2 * log (4 * (max 1 β * exp (-max 1 β)) / ((d.factorial:ℝ)*(d:ℝ)^d))) :=
  exactLaw_of_bounds hd (window_pos hd hw) (A3_upper hd hw) (A3_lower hd hw)

end
end ConstrainedZeta.Hidden.Endpoint
