import Std

namespace SecondaryCount

def clock (q initial : Rat) (correction : Nat → Rat) : Nat → Rat
  | 0 => initial
  | i+1 => q * clock q initial correction i + correction i

def clockSum (q initial : Rat) (correction : Nat → Rat) : Nat → Rat
  | 0 => initial
  | i+1 => clockSum q initial correction i + clock q initial correction (i+1)

def correctionSum (correction : Nat → Rat) : Nat → Rat
  | 0 => 0
  | i+1 => correctionSum correction i + correction i

/-- Exact inclusive geometric sum with arbitrary additive corrections. -/
theorem clock_telescope (q initial : Rat) (correction : Nat → Rat) (i : Nat) :
    (q-1)*clockSum q initial correction i =
      q*clock q initial correction i - initial - correctionSum correction i := by
  induction i with
  | zero => simp only [clockSum, clock, correctionSum]; grind
  | succ i ih =>
    simp only [clockSum, clock, correctionSum]
    grind

def badEndMultiplier (q : Rat) : Rat := 2*q/(q+1)
def share (q : Rat) : Rat := 1/(q+1)

theorem leading_endpoint_balance (q : Rat) (hq : q+1 ≠ 0) :
    badEndMultiplier q/2 = q*share q ∧
    badEndMultiplier q - 1 = (q-1)*share q := by
  have h₁ : badEndMultiplier q*(q+1) = 2*q := Rat.div_mul_cancel hq
  have h₂ : share q*(q+1) = 1 := Rat.div_mul_cancel hq
  constructor <;> grind [Rat.div_def]

/-- Identity for the surplus at a transition before inserting any
asymptotic logarithmic sums. B is the right-end multiplier. -/
theorem endpoint_surplus
    (q B w a b d e start i t t0 l sumT sumL : Rat)
    (hLeading₁ : B/2 = q*w) (hLeading₂ : B-1 = (q-1)*w)
    (hRec : (q-1)*sumT = q*t-t0-b*(sumL-l)-d*(i-1)) :
    (B*t-a*l+e)/2-(B-1)*sumT+a*sumL-(e-start)*i =
      (a+w*b)*sumL+(-a/2-w*b)*l+(w*d+start-e)*i
        +w*t0-w*d+e/2 := by
  have hmul := congrArg (fun v : Rat => w * v) hRec
  grind [Rat.div_def]

theorem critical_log_correction :
    -3*(7/8 : Rat) = -21/8 ∧
    (3/4 : Rat)+(2/7)*(-21/8) = 0 ∧
    -(2/7 : Rat)*(-21/8)/2 = 3/8 := by
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

theorem relaxed_log_threshold_and_constant (a logC : Rat) :
    ((3/4+a/2)+(2/7)*(-21/8))/2 = a/4 ∧
    -(2/7 : Rat)*(-21/8)/2 - (-logC/2) = 3/8+logC/2 := by
  constructor <;> grind [Rat.div_def]

/-- Consequence of the G record gap for an actually increasing record. -/
theorem positive_refresh_slack (i j old new margin : Rat)
    (hgap : new-old ≤ 4*(j-i-margin)) :
    margin-1 ≤ j-i-1-(new-old)/4 := by
  grind [Rat.div_def]

theorem gap_ratio_extra
    (i j old new q sigma endError beginError : Rat)
    (hσ : 0 < sigma) (_hq : 0 < q)
    (hRel : sigma*(q+1) = 4*q)
    (hNew : new/sigma ≤ j+endError) (hOld : 2*i ≤ old+beginError) :
    (new-q*old)/(4*q) ≤
      j-i-1-(new-old)/4 + 1+endError+beginError/2 := by
  have hq0 : 4*q ≠ 0 := by grind
  have hs0 : sigma ≠ 0 := by grind
  have h₁ : (new/sigma)*sigma = new := Rat.div_mul_cancel hs0
  have h₂ : ((new-q*old)/(4*q))*(4*q) = new-q*old := Rat.div_mul_cancel hq0
  have heq : new/sigma-new/4-old/4 = (new-q*old)/(4*q) := by
    grind [Rat.div_def]
  rw [← heq]
  grind [Rat.div_def]

/-- Algebra of the continuous log-height interpolation.
A strictly smaller coefficient leaves room to pay the bounded term. -/
theorem log_square_increment (oldLog ratioLog topLog b : Rat)
    (hOld : 0 ≤ oldLog) (hRatio : 0 ≤ ratioLog) (hTop : ratioLog ≤ topLog)
    (hb : 0 ≤ b) :
    b*((oldLog+ratioLog)^2-oldLog^2) ≤
      b*(2*oldLog*topLog+topLog^2) := by
  have ht0 : 0 ≤ topLog := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hTop hOld
  have h2 := Rat.mul_le_mul_of_nonneg_left hTop hRatio
  have h3 := Rat.mul_le_mul_of_nonneg_right hTop ht0
  have h := Rat.mul_le_mul_of_nonneg_left
    (show (oldLog+ratioLog)^2-oldLog^2 ≤ 2*oldLog*topLog+topLog^2 by grind) hb
  exact h

#print axioms clock_telescope
#print axioms leading_endpoint_balance
#print axioms endpoint_surplus
#print axioms critical_log_correction
#print axioms relaxed_log_threshold_and_constant
#print axioms positive_refresh_slack
#print axioms gap_ratio_extra
#print axioms log_square_increment

theorem activation_slack (t s next sigma M : Rat)
    (hnext : (4-sigma)*next = 4*(t+M)-sigma*s) :
    next-t-1-(sigma*next-sigma*s)/4 = M-1 := by
  grind [Rat.div_def]

theorem activation_recurrence (q t s next sigma M l A e : Rat)
    (hσ : sigma*(q+1)=4*q)
    (ht : t=sigma*s/2-A*l+e)
    (hnext : (4-sigma)*next=4*(t+M)-sigma*s) :
    next=q*s-(q+1)*A*l+(q+1)*(e+M) := by
  have h := congrArg (fun v : Rat => (q+1)*v) hnext
  grind [Rat.div_def]

theorem threshold_shift_cancels_in_clock (q A k old e M : Rat) :
    -(q+1)*(A+k)*old+(q+1)*(e+M+k*old) =
      -(q+1)*A*old+(q+1)*(e+M) := by
  grind

theorem lower_floor_log_surplus (z H l e : Rat)
    (h : 2*z+(3/2)*l ≤ H+e) :
    (3/8)*l-e/4 ≤ z/2-(z-1-H/4)-1 := by
  grind [Rat.div_def]

theorem fixed_threshold_slope (m log2 logq logC model : Rat)
    (hlogq : 0 < logq)
    (hm : logC-2*log2*model ≤ 2*log2*m) :
    logC-2*log2*model ≤ (2*logq)*(log2*m/logq) := by
  have hq : logq ≠ 0 := by grind
  have h : (log2*m/logq)*logq = log2*m := Rat.div_mul_cancel hq
  grind

theorem piecewise_transition_minimum (left center right El Ec Er : Rat)
    (h₁ : Ec = El-(center-left)/2) (h₂ : Er = Ec+(right-center)/2)
    (hl : left ≤ center) (hr : center ≤ right) :
    Ec ≤ El ∧ Ec ≤ Er := by
  constructor <;> grind [Rat.div_def]

#print axioms activation_slack
#print axioms activation_recurrence
#print axioms threshold_shift_cancels_in_clock
#print axioms lower_floor_log_surplus
#print axioms fixed_threshold_slope
#print axioms piecewise_transition_minimum
/-- Two gap inequalities pay the tangent to the logarithm with small error. -/
theorem tangent_gap_budget (gap m K slope H d u : Rat)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hslope : u*H = slope)
    (hgap₁ : m ≤ gap) (hgap₂ : H*d-K ≤ gap) :
    m+slope*d-u*(m+K) ≤ gap := by
  have hh : 0 ≤ 1-u := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left hgap₁ hh
  have h₂ := Rat.mul_le_mul_of_nonneg_left hgap₂ hu
  calc
    m+slope*d-u*(m+K) = (1-u)*m+u*(H*d-K) := by
      rw [← hslope]
      grind
    _ ≤ (1-u)*gap+u*gap := by grind
    _ = gap := by grind

def tailSum (u : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => tailSum u k + u (k+1)

/-- Finite geometric upper bound on inverse record heights. -/
theorem reciprocal_refresh_telescope (q : Rat) (u : Nat → Rat)
    (hstep : ∀ k, q*u (k+1) ≤ u k) (k : Nat) :
    (q-1)*tailSum u k ≤ u 0-u k := by
  induction k with
  | zero => simp only [tailSum]; grind
  | succ k ih =>
    simp only [tailSum]
    have h := hstep k
    grind

#print axioms tangent_gap_budget
#print axioms reciprocal_refresh_telescope
end SecondaryCount





