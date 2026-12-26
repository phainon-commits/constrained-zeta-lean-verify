import Std

namespace FiniteEndpoint

def profile (d steps Z w logW c : Rat) : Rat :=
  d*Z/2 + (2*steps-1+d)*w/4 + c*(1-d)*logW

def hingeCost (d h Z w logW shift : Rat) : Rat :=
  (1+d)*h/4 + shift + max 0 (Z-h/2+w/2+3*logW/4) - Z/2

def accumulatedGain (r : Rat) (v : Nat → Rat) : Nat → Rat
  | 0 => r * v 0
  | n+1 => accumulatedGain r v n + max 0 (r * v (n+1) - v n)

theorem shift_of_gap (r k v next logW : Rat)
    (hk : k*(1-r) = 3) :
    r*(next-k*logW)-(v-k*logW) = r*next-v+3*logW := by
  grind

theorem add_positive_gap (weight current next : Rat)
    (h0 : 0 ≤ weight) (h1 : weight ≤ 1) :
    weight*next ≤ weight*current + max 0 (next-current) := by
  by_cases h : current ≤ next
  · have hp : 0 ≤ next-current := by grind
    rw [Rat.max_def, if_pos hp]
    have hm := Rat.mul_le_mul_of_nonneg_right h1 hp
    grind
  · have hp : ¬ 0 ≤ next-current := by grind
    rw [Rat.max_def, if_neg hp, Rat.add_zero]
    exact Rat.mul_le_mul_of_nonneg_left (by grind) h0

theorem discounted_positive_gains (r : Rat) (v : Nat → Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : Nat) :
    r^(n+1)*v n ≤ accumulatedGain r v n := by
  have weight (i : Nat) : 0 ≤ r^i ∧ r^i ≤ 1 := by
    induction i with
    | zero => simp <;> grind
    | succ i ih =>
      rw [Rat.pow_succ]
      have h0 := Rat.mul_nonneg ih.1 hr0
      have h1 := Rat.mul_le_mul_of_nonneg_left hr1 ih.1
      grind
  induction n with
  | zero => simp <;> grind [accumulatedGain]
  | succ n ih =>
    have hw := weight (n+1)
    have h := add_positive_gap (r^(n+1)) (v n) (r*v (n+1)) hw.1 hw.2
    rw [Rat.pow_succ]
    unfold accumulatedGain
    grind

theorem hinge_minimum (d h Z w logW shift : Rat)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    hingeCost d (2*Z+w+3*logW/2) Z w logW shift ≤
      hingeCost d h Z w logW shift := by
  unfold hingeCost
  have hz : Z-(2*Z+w+3*logW/2)/2+w/2+3*logW/4 = 0 := by
    grind [Rat.div_def]
  rw [hz, Rat.max_def, if_pos (show (0 : Rat) ≤ 0 by grind)]
  by_cases hh : h ≤ 2*Z+w+3*logW/2
  · have hh' : 0 ≤ 2*Z+w+3*logW/2-h := by grind [Rat.div_def]
    have hm := Rat.mul_le_mul_of_nonneg_right hd1 hh'
    have hp : 0 ≤ Z-h/2+w/2+3*logW/4 := by grind [Rat.div_def]
    rw [Rat.max_def, if_pos hp]
    grind [Rat.div_def]
  · have hh' : 0 ≤ h-(2*Z+w+3*logW/2) := by grind [Rat.div_def]
    have hd : 0 ≤ 1+d := by grind
    have hm := Rat.mul_nonneg hd hh'
    have hp : ¬ 0 ≤ Z-h/2+w/2+3*logW/4 := by grind [Rat.div_def]
    rw [Rat.max_def, if_neg hp]
    grind [Rat.div_def]

theorem log_coefficient (r d k c : Rat)
    (hk : k*(1-r) = 3) (hc : 8*c = k*(1+r)) :
    3*(1+d)/8+k*(r-d)/4 = c*(1-d) := by
  grind [Rat.div_def]

theorem hinge_value (r d s Z w logW k c : Rat)
    (hk : k*(1-r) = 3) (hc : 8*c = k*(1+r)) :
    hingeCost d (2*Z+w+3*logW/2) Z w logW
        ((s-1)*w/2+k*(r-d)*logW/4) = profile d s Z w logW c := by
  have h := log_coefficient r d k c hk hc
  have hm := congrArg (fun x : Rat => x*logW) h
  unfold hingeCost profile
  have hz : Z-(2*Z+w+3*logW/2)/2+w/2+3*logW/4 = 0 := by
    grind [Rat.div_def]
  rw [hz, Rat.max_def, if_pos (show (0 : Rat) ≤ 0 by grind)]
  grind [Rat.div_def]

theorem endpoint_substitution (r d s h b Z w logW k c : Rat)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hb : b ≤ Z)
    (hh : 2*b+w+3*logW/2 ≤ h)
    (hk : k*(1-r)=3) (hc : 8*c=k*(1+r)) :
    profile d s Z w logW c ≤
      Z/2-b+(1+d)*h/4+(s-1)*w/2+k*(r-d)*logW/4 := by
  have hC := log_coefficient r d k c hk hc
  have hm := congrArg (fun x : Rat => x*logW) hC
  have hpos : 0 ≤ 1+d := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hh hpos
  have hs : 0 ≤ 1-d := by grind
  have hmul' := Rat.mul_le_mul_of_nonneg_left hb hs
  unfold profile
  grind [Rat.div_def]

theorem adjacent_difference (r d s Z w logW c : Rat) :
    profile (r*d) (s+1) Z w logW c - profile d s Z w logW c =
      w/2-(1-r)*d*(Z/2+w/4-c*logW) := by
  unfold profile
  grind [Rat.div_def]

theorem adjacent_increments_nondecreasing (r d w gate : Rat)
    (hr1 : r ≤ 1) (hd : 0 ≤ d) (hg : 0 ≤ gate) :
    w/2-(1-r)*d*gate ≤ w/2-(1-r)*(r*d)*gate := by
  have hr : r*d ≤ d := by
    have := Rat.mul_le_mul_of_nonneg_right hr1 hd
    grind
  have hs : 0 ≤ 1-r := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left hr hs
  have hn := Rat.mul_le_mul_of_nonneg_right hm hg
  grind

theorem critical_first_width (r w logW K h : Rat)
    (hh : (1-r)*h = 2*w+3*logW) (hK : 0 < K) :
    (1-r)*h/4-w/2-3*logW/4-2*K < 0 := by
  grind [Rat.div_def]

theorem signed_interval_length (left right : Rat) :
    right-left ≤ max 0 (right-left) := by
  rw [Rat.max_def]
  split <;> grind

#print axioms shift_of_gap
#print axioms add_positive_gap
#print axioms discounted_positive_gains
#print axioms hinge_minimum
#print axioms log_coefficient
#print axioms hinge_value
#print axioms endpoint_substitution
#print axioms adjacent_difference
#print axioms adjacent_increments_nondecreasing
#print axioms critical_first_width
#print axioms signed_interval_length

def partialTotal (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => partialTotal f n + f n

theorem backward_renewal_total (r : Rat) (v logStep : Nat → Rat)
    (hStep : ∀ i, v i = r*v (i+1)+3*logStep i) (n : Nat) :
    (1-r)*partialTotal v (n+1) = v n-r*v 0+3*partialTotal logStep n := by
  induction n with
  | zero =>
    simp [partialTotal]
    grind
  | succ n ih =>
    simp only [partialTotal] at ih ⊢
    have hs := hStep n
    grind

theorem profile_is_hinge_lower_bound (r d s h Z w logW k c : Rat)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hk : k*(1-r) = 3)
    (hc : 8*c = k*(1+r)) :
    profile d s Z w logW c ≤
      hingeCost d h Z w logW ((s-1)*w/2+k*(r-d)*logW/4) := by
  rw [← hinge_value r d s Z w logW k c hk hc]
  exact hinge_minimum d h Z w logW _ hd0 hd1

theorem far_padding (i ell M const : Rat)
    (hi : 2*M+const/2 ≤ i) (hFar : 4*i ≤ ell) :
    3*ell-2*i+const ≤ 4*(ell-i-M) := by
  grind [Rat.div_def]

#print axioms backward_renewal_total
#print axioms profile_is_hinge_lower_bound
#print axioms far_padding

end FiniteEndpoint