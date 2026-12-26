import Std

/- Rational algebra used in the two-radius lower bound. The analytic
   Gamma identity, Parseval, and the norm estimates are external inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace TwoRadii

def prefixSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

theorem prefixSumNonnegative (f : Nat → Rat) (n : Nat)
    (h : ∀ j < n, 0 ≤ f j) :
    0 ≤ prefixSum f n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    exact Rat.add_nonneg (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self n))

theorem covarianceCrossTerm (a d v : Nat → Rat) (n : Nat) (dn vn : Rat) :
    prefixSum (fun j => a j * (dn - d j) * (vn - v j)) n =
      prefixSum a n * dn * vn -
        prefixSum (fun j => a j * d j) n * vn -
        prefixSum (fun j => a j * v j) n * dn +
        prefixSum (fun j => a j * d j * v j) n := by
  induction n with
  | zero => simp only [prefixSum]; grind
  | succ n ih =>
    simp only [prefixSum, ih]
    grind

theorem weightedCovarianceNonnegative (a d v : Nat → Rat) (n : Nat)
    (ha : ∀ j < n, 0 ≤ a j)
    (hd : ∀ i j, i ≤ j → j < n → d i ≤ d j)
    (hv : ∀ i j, i ≤ j → j < n → v i ≤ v j) :
    prefixSum (fun j => a j * d j) n * prefixSum (fun j => a j * v j) n ≤
      prefixSum a n * prefixSum (fun j => a j * d j * v j) n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have previous := ih
      (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun i j hij hj => hd i j hij (Nat.lt_succ_of_lt hj))
      (fun i j hij hj => hv i j hij (Nat.lt_succ_of_lt hj))
    have han := ha n (Nat.lt_succ_self n)
    have crossNonnegative :
        0 ≤ prefixSum (fun j => a j * (d n - d j) * (v n - v j)) n := by
      apply prefixSumNonnegative
      intro j hj
      have hd' := (Rat.le_iff_sub_nonneg _ _).mp
        (hd j n (Nat.le_of_lt hj) (Nat.lt_succ_self n))
      have hv' := (Rat.le_iff_sub_nonneg _ _).mp
        (hv j n (Nat.le_of_lt hj) (Nat.lt_succ_self n))
      exact Rat.mul_nonneg (Rat.mul_nonneg (ha j (Nat.lt_succ_of_lt hj)) hd') hv'
    have crossContribution := Rat.mul_nonneg han crossNonnegative
    rw [covarianceCrossTerm] at crossContribution
    simp only [prefixSum]
    grind

theorem crossDivide (x y a b : Rat) (ha : 0 < a) (hb : 0 < b)
    (h : x * b ≤ y * a) : x / a ≤ y / b := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ha hb)
  calc
    x / a * (a * b) = (x / a * a) * b := (Rat.mul_assoc _ _ _).symm
    _ = x * b := by rw [Rat.div_mul_cancel (Rat.ne_of_gt ha)]
    _ ≤ y * a := h
    _ = (y / b * b) * a := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)]
    _ = y / b * (a * b) := by rw [Rat.mul_assoc, Rat.mul_comm b a]

theorem divideNonnegative (x a : Rat) (hx : 0 ≤ x) (ha : 0 < a) :
    0 ≤ x / a := by
  apply Rat.le_of_mul_le_mul_right _ ha
  rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt ha)]
  exact hx

theorem tiltedWeightedMean (a d v : Nat → Rat) (n : Nat)
    (ha : ∀ j < n, 0 ≤ a j)
    (hd : ∀ i j, i ≤ j → j < n → d i ≤ d j)
    (hv : ∀ i j, i ≤ j → j < n → v i ≤ v j)
    (hs : 0 < prefixSum a n)
    (ht : 0 < prefixSum (fun j => a j * v j) n) :
    prefixSum (fun j => a j * d j) n / prefixSum a n ≤
      prefixSum (fun j => a j * d j * v j) n / prefixSum (fun j => a j * v j) n := by
  apply crossDivide _ _ _ _ hs ht
  simpa only [Rat.mul_comm (prefixSum a n)] using weightedCovarianceNonnegative a d v n ha hd hv

theorem tiltedSquaredRatioGrowth (a d v : Nat → Rat) (n : Nat) (s1 s2 : Rat)
    (ha : ∀ j < n, 0 ≤ a j) (hn : ∀ j < n, 0 ≤ d j)
    (hd : ∀ i j, i ≤ j → j < n → d i ≤ d j)
    (hv : ∀ i j, i ≤ j → j < n → v i ≤ v j)
    (hs : 0 < prefixSum a n)
    (ht : 0 < prefixSum (fun j => a j * v j) n)
    (hs2 : 0 ≤ s2) (growth : 16 * s1 ≤ s2) :
    16 * (s1 * (prefixSum (fun j => a j * d j) n / prefixSum a n)) ≤
      s2 * (prefixSum (fun j => a j * d j * v j) n / prefixSum (fun j => a j * v j) n) := by
  let mean1 := prefixSum (fun j => a j * d j) n / prefixSum a n
  let mean2 := prefixSum (fun j => a j * d j * v j) n / prefixSum (fun j => a j * v j) n
  change 16 * (s1 * mean1) ≤ s2 * mean2
  have sumNonnegative := prefixSumNonnegative _ n (fun j hj => Rat.mul_nonneg (ha j hj) (hn j hj))
  have meanNonnegative : 0 ≤ mean1 := divideNonnegative _ _ sumNonnegative hs
  have meansOrdered : mean1 ≤ mean2 := tiltedWeightedMean a d v n ha hd hv hs ht
  calc
    16 * (s1 * mean1) = (16 * s1) * mean1 := (Rat.mul_assoc _ _ _).symm
    _ ≤ s2 * mean1 := Rat.mul_le_mul_of_nonneg_right growth meanNonnegative
    _ ≤ s2 * mean2 := Rat.mul_le_mul_of_nonneg_left meansOrdered hs2

theorem monotoneOfSteps (f : Nat → Rat)
    (h : ∀ j, f j ≤ f (j + 1)) (i j : Nat) (hij : i ≤ j) :
    f i ≤ f j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
    exact Rat.le_refl
  | succ j ih =>
    by_cases hi : i = j + 1
    · rw [hi]
      exact Rat.le_refl
    · exact Rat.le_trans (ih (by omega)) (h j)

theorem positivePowersMonotone (base : Rat) (h : 1 ≤ base)
    (i j : Nat) (hij : i ≤ j) :
    base ^ i ≤ base ^ j := by
  apply monotoneOfSteps (fun k => base ^ k) _ i j hij
  intro k
  have hn : 0 ≤ base := by grind
  simpa only [Rat.pow_succ, Rat.mul_one] using
    Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n := k) hn)

theorem gammaStepGrowth (x beta current next : Rat)
    (hx : 0 < x) (hb : 0 < beta) (hc : 0 < current)
    (hstep : next * x = current * (x + beta)) :
    current < next := by
  have hsum : x < x + beta := by grind
  have hprod := Rat.mul_lt_mul_of_pos_left hsum hc
  rw [← hstep] at hprod
  exact Rat.lt_of_mul_lt_mul_right hprod (Rat.le_of_lt hx)

theorem gammaSequencePositive (g : Nat → Rat) (beta : Rat)
    (hb : 0 < beta) (h0 : 0 < g 0)
    (step : ∀ j, g (j + 1) * ((j : Rat) + 2) =
      g j * ((j : Rat) + 2 + beta)) (j : Nat) :
    0 < g j := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hj : 0 ≤ (j : Rat) := Rat.natCast_nonneg
    have hx : 0 < (j : Rat) + 2 := by grind
    have hnext := gammaStepGrowth _ _ _ _ hx hb ih (step j)
    grind

theorem squareMonotone (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have hy := Rat.le_trans hx hxy
  have first := Rat.mul_le_mul_of_nonneg_left hxy hx
  have second := Rat.mul_le_mul_of_nonneg_right hxy hy
  grind

theorem squareStrictlyMonotone (x y : Rat) (hx : 0 ≤ x) (hxy : x < y) :
    x ^ 2 < y ^ 2 := by
  have hy : 0 < y := by grind
  have first := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hxy) hx
  have second := Rat.mul_lt_mul_of_pos_right hxy hy
  grind

theorem gammaWeightMonotone (g : Nat → Rat) (beta : Rat)
    (hb : 0 < beta) (h0 : 0 < g 0)
    (step : ∀ j, g (j + 1) * ((j : Rat) + 2) =
      g j * ((j : Rat) + 2 + beta))
    (i j : Nat) (hij : i ≤ j) :
    ((i : Rat) * g i) ^ 2 ≤ ((j : Rat) * g j) ^ 2 := by
  apply monotoneOfSteps (fun k => ((k : Rat) * g k) ^ 2) _ i j hij
  intro k
  have hk : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  have hk1 : (k : Rat) ≤ ((k + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_succ k)
  have hk1nonnegative := Rat.le_trans hk hk1
  have hgp := gammaSequencePositive g beta hb h0 step k
  have hx : 0 < (k : Rat) + 2 := by grind
  have hg := Rat.le_of_lt (gammaStepGrowth _ _ _ _ hx hb hgp (step k))
  have hstep : (k : Rat) * g k ≤ ((k + 1 : Nat) : Rat) * g (k + 1) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hk1 (Rat.le_of_lt hgp))
      (Rat.mul_le_mul_of_nonneg_left hg hk1nonnegative)
  exact squareMonotone _ _ (Rat.mul_nonneg hk (Rat.le_of_lt hgp)) hstep

theorem squaredRatioSeparation (q1 q2 : Rat) (hq2 : 0 ≤ q2)
    (growth : 16 * q1 ^ 2 ≤ q2 ^ 2) :
    q1 ≤ 1 / 2 ∨ 2 ≤ q2 := by
  by_cases small : q1 ≤ 1 / 2
  · exact Or.inl small
  · right
    apply Rat.not_lt.mp
    intro large
    have hq1 := Rat.not_le.mp small
    have first := squareStrictlyMonotone _ _ (by decide +kernel : (0 : Rat) ≤ 1 / 2) hq1
    have second := squareStrictlyMonotone _ _ hq2 large
    have scaled := Rat.mul_lt_mul_of_pos_left first (by decide +kernel : (0 : Rat) < 16)
    grind

theorem chooseRadius (u1 v1 u2 v2 : Rat)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hv2 : 0 ≤ v2)
    (growth : 16 * (v1 / u1) ^ 2 ≤ (v2 / u2) ^ 2) :
    2 * v1 ≤ u1 ∨ 2 * u2 ≤ v2 := by
  have hq2 : 0 ≤ v2 / u2 := divideNonnegative _ _ hv2 hu2
  rcases squaredRatioSeparation _ _ hq2 growth with small | large
  · left
    have h := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt hu1)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hu1)] at h
    grind
  · right
    have h := Rat.mul_le_mul_of_nonneg_right large (Rat.le_of_lt hu2)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hu2)] at h
    exact h

theorem reverseTriangleGap (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (separation : 2 * v ≤ u ∨ 2 * u ≤ v) :
    (u + v) / 3 ≤ (u - v).abs := by
  cases separation with
  | inl h =>
    have hv2 : v ≤ 2 * v := by
      calc
        v = v + 0 := (Rat.add_zero v).symm
        _ ≤ v + v := Rat.add_le_add_left.mpr hv
        _ = 2 * v := by grind
    have hs : 0 ≤ u - v := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_trans hv2 h)
    rw [Rat.abs_of_nonneg hs]
    grind
  | inr h =>
    have hs : u - v ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hs]
    grind

theorem absorbRemainder (u v h rem eta e : Rat)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (heta : eta ≤ 1 / 6)
    (separation : 2 * v ≤ u ∨ 2 * u ≤ v)
    (triangle : (u - v).abs ≤ h + rem)
    (remainder : rem ≤ eta * (u + v) + e) :
    (u + v) / 6 ≤ h + e := by
  have gap := reverseTriangleGap u v hu hv separation
  have small := Rat.mul_le_mul_of_nonneg_right heta (Rat.add_nonneg hu hv)
  grind

theorem oppositeOrderCounterexample :
    ¬ ((1 * 0 + 1 * 1 : Rat) * (1 * 1 + 1 * 0) ≤
      (1 + 1) * (1 * 0 * 1 + 1 * 1 * 0)) := by decide +kernel

theorem insufficientGrowthCounterexample :
    ((4 : Rat) * (3 / 4) ^ 2 ≤ (3 / 2) ^ 2) ∧
      ¬ ((3 / 4 : Rat) ≤ 1 / 2 ∨ 2 ≤ (3 / 2 : Rat)) := by decide +kernel

theorem unabsorbedRemainderCounterexample :
    ((2 * 1 : Rat) ≤ 2) ∧
      ((2 - 1 : Rat).abs ≤ 0 + 1) ∧
      ((1 : Rat) ≤ (1 / 3) * (2 + 1) + 0) ∧
      ¬ ((2 + 1 : Rat) / 6 ≤ 0 + 0) := by decide +kernel

#print axioms prefixSumNonnegative
#print axioms covarianceCrossTerm
#print axioms weightedCovarianceNonnegative
#print axioms crossDivide
#print axioms divideNonnegative
#print axioms tiltedWeightedMean
#print axioms tiltedSquaredRatioGrowth
#print axioms monotoneOfSteps
#print axioms positivePowersMonotone
#print axioms gammaStepGrowth
#print axioms gammaSequencePositive
#print axioms squareMonotone
#print axioms squareStrictlyMonotone
#print axioms gammaWeightMonotone
#print axioms squaredRatioSeparation
#print axioms chooseRadius
#print axioms reverseTriangleGap
#print axioms absorbRemainder
#print axioms oppositeOrderCounterexample
#print axioms insufficientGrowthCounterexample
#print axioms unabsorbedRemainderCounterexample

end TwoRadii
