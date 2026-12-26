import Analysis.EndpointCheb
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Exponential representation and a uniform elementary log bound for the
endpoint polynomial on its increasing-argument side. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open Real
noncomputable section
variable {r δ B x a : ℝ}

def phase (r : ℝ) := log ((1+r)/(1-r))

theorem phase_exp (hr : 0 ≤ r) (hu : r < 1) :
    exp (phase r) = (1+r)/(1-r) := by
  exact exp_log (div_pos (by linarith) (by linarith))

theorem phase_bound (hr : 0 ≤ r) (hu : r < 1) :
    2*r/(1+r) ≤ phase r ∧ phase r ≤ 2*r/(1-r) := by
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have hi := log_le_sub_one_of_pos (div_pos hm hp)
  have hj := log_le_sub_one_of_pos (div_pos hp hm)
  rw [log_div hm.ne' hp.ne'] at hi
  rw [log_div hp.ne' hm.ne'] at hj
  unfold phase
  rw [log_div hp.ne' hm.ne']
  constructor
  · have h : 2*r/(1+r) = 1 - (1-r)/(1+r) := by field_simp; ring
    rw [h]
    linarith
  · have h : 2*r/(1-r) = (1+r)/(1-r) - 1 := by field_simp; ring
    rw [h]
    linarith

theorem cheb_exp (n : ℕ) (t : ℝ) :
    cheb n ((exp t + exp (-t))/2) =
      (exp (n*t) + exp (-(n*t)))/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have h (b : ℝ) : exp b * exp (-(b:ℝ)) = 1 := by rw [← exp_add]; simp
    rw [cheb_add_two, h1, h0]
    have h2 : ((↑(n+2 : ℕ) : ℝ)*t) = (n:ℝ)*t + t + t := by push_cast; ring
    have h3 : ((↑(n+1 : ℕ) : ℝ)*t) = (n:ℝ)*t + t := by push_cast; ring
    rw [h2, h3]
    simp only [neg_add, exp_add]
    linear_combination (exp (n*t) + exp (-(n*t))) / 2 * h t

theorem phase_arg (hr : 0 ≤ r) (hu : r < 1) :
    (exp (phase r) + exp (-phase r))/2 = (1+r^2)/(1-r^2) := by
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have hs : 0 < 1-r^2 := by nlinarith
  rw [exp_neg, phase_exp hr hu]
  field_simp
  ring

theorem endpoint_exp (n : ℕ) (hx : x ≤ δ) (hB : δ < B) :
    4 * endpoint n δ B x =
      2 + exp (n*phase (√((δ-x)/(B-x)))) + exp (-(n*phase (√((δ-x)/(B-x))))) := by
  have hp : 0 < B-x := by linarith
  have hm : 0 < B-δ := by linarith
  have hn : 0 ≤ (δ-x)/(B-x) := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hs : (δ-x)/(B-x) < 1 := (div_lt_one hp).mpr (by linarith)
  have hr : √((δ-x)/(B-x)) < 1 := by nlinarith [sq_sqrt hn]
  have he := phase_arg (sqrt_nonneg _) hr
  rw [sq_sqrt hn] at he
  have hv : (1 + (δ-x)/(B-x))/(1 - (δ-x)/(B-x)) = (B+δ-2*x)/(B-δ) := by
    have hz : 0 < 1 - (δ-x)/(B-x) := sub_pos.mpr hs
    apply (div_eq_div_iff hz.ne' hm.ne').mpr
    field_simp
    ring
  rw [hv] at he
  change 4 * ((1 + cheb n ((B+δ-2*x)/(B-δ))) / 2) = _
  rw [← he, cheb_exp]
  ring

end
end ConstrainedZeta.Hidden.Endpoint
