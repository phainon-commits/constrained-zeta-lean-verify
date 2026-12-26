import Std

/- Rational algebra from the paired rows, triple zeros, and first crossings.
The analytic estimates that supply the premises are external to this module. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace PairedRows

theorem absProduct (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
          Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
    · have hy' : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hxy : x * y ≤ 0 := by
        simpa only [Rat.mul_zero] using Rat.mul_le_mul_of_nonneg_left hy' hx
      rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy', Rat.abs_of_nonpos hxy]
      grind
  · have hx' : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    by_cases hy : 0 ≤ y
    · have hxy : x * y ≤ 0 := by
        simpa only [Rat.zero_mul] using Rat.mul_le_mul_of_nonneg_right hx' hy
      rw [Rat.abs_of_nonpos hx', Rat.abs_of_nonneg hy, Rat.abs_of_nonpos hxy]
      grind
    · have hy' : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hnegx : 0 ≤ -x := by grind
      have hnegy : 0 ≤ -y := by grind
      have hxy : 0 ≤ x * y := by
        have hnegprod := Rat.mul_nonneg hnegx hnegy
        grind
      rw [Rat.abs_of_nonpos hx', Rat.abs_of_nonpos hy', Rat.abs_of_nonneg hxy]
      grind

theorem absBounds (x : Rat) : -x.abs ≤ x ∧ x ≤ x.abs := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]
    grind
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx))]
    grind

theorem absSum (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  obtain ⟨hxl, hxu⟩ := absBounds x
  obtain ⟨hyl, hyu⟩ := absBounds y
  by_cases hsum : 0 ≤ x + y
  · rw [Rat.abs_of_nonneg hsum]
    grind
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hsum))]
    grind

theorem threeResiduals (r1 r2 drift : Rat) :
    (r1 - r2 - drift).abs ≤ r1.abs + r2.abs + drift.abs := by
  have h1 := absSum r1 (-r2)
  have h2 := absSum (r1 - r2) (-drift)
  simp only [Rat.abs_neg, ← Rat.sub_eq_add_neg] at h1 h2
  grind

def observation (u b gamma d w z : Rat) : Rat :=
  u + b * d ^ 2 * w + gamma * d * z

theorem squareDifference (d1 d2 : Rat) :
    d1 ^ 2 - d2 ^ 2 = (d1 - d2) * (d1 + d2) := by
  grind

theorem pairedRowsFactor (u1 u2 b gamma d1 d2 w z : Rat) :
    observation u1 b gamma d1 w z - observation u2 b gamma d2 w z - (u1 - u2) =
      (d1 - d2) * (b * (d1 + d2) * w + gamma * z) := by
  have identity := squareDifference d1 d2
  simp only [observation]
  grind

theorem normalizedPair (u1 u2 b gamma d1 d2 w z : Rat) (hg : gamma ≠ 0) :
    observation u1 b gamma d1 w z - observation u2 b gamma d2 w z - (u1 - u2) =
      (gamma * (d1 - d2)) * ((b / gamma) * (d1 + d2) * w + z) := by
  rw [pairedRowsFactor]
  have cancel : (b / gamma) * gamma = b := Rat.div_mul_cancel hg
  grind

theorem pairedRowsBound (u1 u2 b gamma d1 d2 w z budget drift gap : Rat)
    (hg : gamma ≠ 0) (separation : gap ≤ (gamma * (d1 - d2)).abs)
    (h1 : (observation u1 b gamma d1 w z).abs ≤ budget)
    (h2 : (observation u2 b gamma d2 w z).abs ≤ budget)
    (hmove : (u1 - u2).abs ≤ drift) :
    gap * ((b / gamma) * (d1 + d2) * w + z).abs ≤ 2 * budget + drift := by
  have bound := threeResiduals (observation u1 b gamma d1 w z)
    (observation u2 b gamma d2 w z) (u1 - u2)
  rw [normalizedPair u1 u2 b gamma d1 d2 w z hg, absProduct] at bound
  have small := Rat.mul_le_mul_of_nonneg_right separation
    (Rat.abs_nonneg (x := (b / gamma) * (d1 + d2) * w + z))
  grind

theorem absorbAuxiliaryNorm (u w z p a eta : Rat)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hz : 0 ≤ z) (hp : 0 ≤ p) (heta : eta ≤ 1 / 2)
    (h : u ≤ a * (p + w + z) + eta * (u + w + z)) :
    u + w + z ≤ 2 * (a + 1) * (p + w + z) := by
  have scaled := Rat.mul_le_mul_of_nonneg_right heta (Rat.add_nonneg (Rat.add_nonneg hu hw) hz)
  grind

theorem absorbThreePeaks (u w z p a b c eta : Rat)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : w ≤ c * (p + eta * (u + w + z)))
    (hZ : z ≤ b * (p + eta * (u + w + z) + w))
    (hU : u ≤ a * (p + eta * (u + w + z) + w + z))
    (small : 2 * ((1 + a) * (1 + b) * (1 + c) - 1) * eta ≤ 1) :
    u + w + z ≤ 2 * ((1 + a) * (1 + b) * (1 + c) - 1) * p := by
  let s := u + w + z
  let q := p + eta * s
  let factor := (1 + a) * (1 + b) * (1 + c) - 1
  change w ≤ c * q at hW
  change z ≤ b * (q + w) at hZ
  change u ≤ a * (q + w + z) at hU
  change 2 * factor * eta ≤ 1 at small
  change s ≤ 2 * factor * p
  have zBound : z ≤ b * (1 + c) * q := by
    have order : q + w ≤ (1 + c) * q := by grind
    have scaled := Rat.mul_le_mul_of_nonneg_left order hb
    grind
  have uBound : u ≤ a * (1 + b) * (1 + c) * q := by
    have order : q + w + z ≤ (1 + b) * (1 + c) * q := by grind
    have scaled := Rat.mul_le_mul_of_nonneg_left order ha
    grind
  have total : s ≤ factor * q := by
    dsimp [s, factor]
    grind
  have hS : 0 ≤ s := Rat.add_nonneg (Rat.add_nonneg hu hw) hz
  have scaled := Rat.mul_le_mul_of_nonneg_right small hS
  dsimp [q] at total
  grind

theorem mirroredRows (b gamma d w : Rat) (hd : d ≠ 0) :
    observation (-b * d ^ 2 * w) b gamma d w 0 = 0 ∧
    observation (-b * d ^ 2 * w) b gamma (-d) w 0 = 0 ∧
    0 < (d - (-d)).abs := by
  constructor
  · simp only [observation]
    grind
  constructor
  · simp only [observation]
    grind
  · apply Rat.abs_pos_iff.mpr
    grind

theorem separatedRowsDoSeeW (u b gamma d1 d2 w : Rat)
    (hb : b ≠ 0) (difference : d1 - d2 ≠ 0) (sum : d1 + d2 ≠ 0)
    (h1 : observation u b gamma d1 w 0 = 0)
    (h2 : observation u b gamma d2 w 0 = 0) : w = 0 := by
  have factor := pairedRowsFactor u u b gamma d1 d2 w 0
  rw [h1, h2] at factor
  grind

-- With q=j+2 and f=(j+1)!, the following is the coefficient identity
-- for B_{x(D+2)P}=-x B_P.  The sign flips at the increased degree.
theorem factorialLiftMonomial (sign coefficient q f : Rat) (hq : 0 < q) (hf : 0 < f) :
    ((-sign) * (q * coefficient)) / (q * f) = -(sign * coefficient / f) := by
  have positive := Rat.mul_pos hq hf
  have leftCancel : ((-sign) * (q * coefficient)) / (q * f) * (q * f) =
      (-sign) * (q * coefficient) := Rat.div_mul_cancel (Rat.ne_of_gt positive)
  have cancel : (sign * coefficient / f) * f = sign * coefficient := Rat.div_mul_cancel (Rat.ne_of_gt hf)
  have products : ((-sign) * (q * coefficient)) / (q * f) * (q * f) =
      -(sign * coefficient / f) * (q * f) := by
    rw [leftCancel]
    grind
  apply Rat.le_antisymm
  · exact Rat.le_of_mul_le_mul_right (by rw [products]; exact Rat.le_refl) positive
  · exact Rat.le_of_mul_le_mul_right (by rw [products]; exact Rat.le_refl) positive

structure Jet where
  value : Rat
  first : Rat
  second : Rat

def Jet.mul (p q : Jet) : Jet :=
  ⟨p.value * q.value,
   p.first * q.value + p.value * q.first,
   p.second * q.value + 2 * p.first * q.first + p.value * q.second⟩

def Jet.euler (x : Rat) (p : Jet) : Rat := x * p.first

def Jet.eulerTwice (x : Rat) (p : Jet) : Rat := x * p.first + x ^ 2 * p.second

def linearRootJet (x a : Rat) : Jet := ⟨1 - x / a, -1 / a, 0⟩

theorem tripleRootJet (a : Rat) (r : Jet) (ha : a ≠ 0) :
    let factor := linearRootJet a a
    let result := ((factor.mul factor).mul factor).mul r
    result.value = 0 ∧ result.euler a = 0 ∧ result.eulerTwice a = 0 := by
  have one : a / a = 1 := by
    apply Rat.le_antisymm
    · have product : a / a * a = a := Rat.div_mul_cancel ha
      grind
    · have product : a / a * a = a := Rat.div_mul_cancel ha
      grind
  simp [linearRootJet, Jet.mul, Jet.euler, Jet.eulerTwice, one] <;> grind

theorem doubleRootCanLeaveSecondEuler :
    let factor := linearRootJet 1 1
    let result := factor.mul factor
    result.euler 1 = 0 ∧ result.eulerTwice 1 = 2 := by
  decide +kernel

theorem firstCrossingExists (value target : Nat → Rat) (lo hi : Nat)
    (order : lo < hi) (below : value lo < target lo) (above : target hi ≤ value hi) :
    ∃ k, lo < k ∧ k ≤ hi ∧ target k ≤ value k ∧
      ∀ i, lo ≤ i → i < k → value i < target i := by
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    by_cases earlier : ∃ i, lo < i ∧ i < hi ∧ target i ≤ value i
    · obtain ⟨i, hilow, hihigh, atI⟩ := earlier
      obtain ⟨k, hlo, hki, atK, beforeK⟩ := ih i hihigh hilow atI
      exact ⟨k, hlo, Nat.le_trans hki (Nat.le_of_lt hihigh), atK, beforeK⟩
    · refine ⟨hi, order, Nat.le_refl _, above, ?_⟩
      intro i hlo hhi
      by_cases same : i = lo
      · simpa only [same] using below
      · apply Rat.not_le.mp
        intro crossed
        exact earlier ⟨i, by omega, hhi, crossed⟩

theorem crossingStepBand (previous current previousTarget currentTarget step : Rat)
    (stepPositive : 0 < step) (targetMonotone : previousTarget ≤ currentTarget)
    (before : previous < previousTarget) (above : currentTarget ≤ current)
    (stepLimit : current ≤ step * previous) :
    currentTarget ≤ current ∧ current < step * currentTarget := by
  have order : previous < currentTarget := by grind
  have scaled := Rat.mul_lt_mul_of_pos_left order stepPositive
  exact ⟨above, by grind⟩

theorem firstCrossingBand (value target : Nat → Rat) (lo hi : Nat) (step : Rat)
    (order : lo < hi) (below : value lo < target lo) (above : target hi ≤ value hi)
    (stepPositive : 0 < step)
    (targetMonotone : ∀ k, target k ≤ target (k + 1))
    (stepLimit : ∀ k, value (k + 1) ≤ step * value k) :
    ∃ k, lo < k ∧ k ≤ hi ∧ target k ≤ value k ∧ value k < step * target k ∧
      ∀ i, lo ≤ i → i < k → value i < target i := by
  obtain ⟨k, hlo, hhi, atK, beforeK⟩ := firstCrossingExists value target lo hi order below above
  have equal : k - 1 + 1 = k := by omega
  have targets := targetMonotone (k - 1)
  have steps := stepLimit (k - 1)
  rw [equal] at targets steps
  have band := crossingStepBand (value (k - 1)) (value k) (target (k - 1)) (target k) step
    stepPositive targets (beforeK (k - 1) (by omega) (by omega)) atK steps
  exact ⟨k, hlo, hhi, band.1, band.2, beforeK⟩

theorem jumpCanMissCrossingBand :
    (1 : Rat) < 2 ∧ (3 : Rat) ≤ 10 ∧ ¬ ((10 : Rat) < 2 * 3) := by
  decide +kernel

theorem fallingTargetCanMissCrossingBand :
    (4 : Rat) < 5 ∧ (1 : Rat) ≤ 8 ∧ (8 : Rat) ≤ 2 * 4 ∧ ¬ ((8 : Rat) < 2 * 1) := by
  decide +kernel

#print axioms absProduct
#print axioms absBounds
#print axioms absSum
#print axioms threeResiduals
#print axioms squareDifference
#print axioms pairedRowsFactor
#print axioms normalizedPair
#print axioms pairedRowsBound
#print axioms absorbAuxiliaryNorm
#print axioms absorbThreePeaks
#print axioms mirroredRows
#print axioms separatedRowsDoSeeW
#print axioms factorialLiftMonomial
#print axioms tripleRootJet
#print axioms doubleRootCanLeaveSecondEuler
#print axioms firstCrossingExists
#print axioms crossingStepBand
#print axioms firstCrossingBand
#print axioms jumpCanMissCrossingBand
#print axioms fallingTargetCanMissCrossingBand

end PairedRows
