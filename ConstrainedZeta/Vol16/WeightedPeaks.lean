import Std

/- Ordered rational algebra for weighted peak selection and reflection scales.
Continuity, differentiability, analytic estimates, and Laplace integrals enter
the mathematical proof separately. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace WeightedPeaks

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

theorem dominatesAbs (r x : Rat) (lower : -r ≤ x) (upper : x ≤ r) : x.abs ≤ r := by
  by_cases hx : 0 ≤ x
  · rwa [Rat.abs_of_nonneg hx]
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hx))]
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
  apply dominatesAbs
  · grind
  · grind

theorem smallSlopeGap (a slope c v : Rat)
    (hc : 0 < c) (ha : a ≤ -c) (hs : slope ≤ c / 2) :
    (c / 2) * v.abs ≤ (a * v + slope * v).abs := by
  have hsum : a + slope ≤ 0 := by grind
  have hgap : c / 2 ≤ (a + slope).abs := by
    rw [Rat.abs_of_nonpos hsum]
    grind
  calc
    (c / 2) * v.abs ≤ (a + slope).abs * v.abs :=
      Rat.mul_le_mul_of_nonneg_right hgap Rat.abs_nonneg
    _ = ((a + slope) * v).abs := (absProduct _ _).symm
    _ = (a * v + slope * v).abs := by rw [Rat.add_mul]

theorem largeSlopeGap (a slope c C v : Rat)
    (hc : 0 < c) (hcc : c ≤ C) (ha : -C ≤ a) (hs : 2 * C ≤ slope) :
    (c / 2) * v.abs ≤ (a * v + slope * v).abs := by
  have hsum : 0 ≤ a + slope := by grind
  have hgap : c / 2 ≤ (a + slope).abs := by
    rw [Rat.abs_of_nonneg hsum]
    grind
  calc
    (c / 2) * v.abs ≤ (a + slope).abs * v.abs :=
      Rat.mul_le_mul_of_nonneg_right hgap Rat.abs_nonneg
    _ = ((a + slope) * v).abs := (absProduct _ _).symm
    _ = (a * v + slope * v).abs := by rw [Rat.add_mul]

theorem separatedPeak (a slope c C v M residual : Rat)
    (hc : 0 < c) (hcc : c ≤ C) (halower : -C ≤ a) (haupper : a ≤ -c)
    (hs : slope ≤ c / 2 ∨ 2 * C ≤ slope)
    (hpeak : v.abs = M) (hres : (a * v + slope * v).abs ≤ residual) :
    (c / 2) * M ≤ residual := by
  rw [← hpeak]
  rcases hs with low | high
  · exact Rat.le_trans (smallSlopeGap a slope c v hc haupper low) hres
  · exact Rat.le_trans (largeSlopeGap a slope c C v hc hcc halower high) hres

theorem signedSeparatedPeak (a slope c C v M residual : Rat)
    (hc : 0 < c) (hcc : c ≤ C) (habsLower : c ≤ a.abs) (habsUpper : a.abs ≤ C)
    (hs0 : 0 ≤ slope) (hs : slope ≤ c / 2 ∨ 2 * C ≤ slope)
    (hpeak : v.abs = M) (hres : (a * v + slope * v).abs ≤ residual) :
    (c / 2) * M ≤ residual := by
  have hlo : -C ≤ a := by
    have hbounds := (absBounds a).1
    grind
  by_cases ha : a ≤ 0
  · rw [Rat.abs_of_nonpos ha] at habsLower
    have hhi : a ≤ -c := by grind
    exact separatedPeak a slope c C v M residual hc hcc hlo hhi hs hpeak hres
  · have hapos := Rat.le_of_lt (Rat.not_le.mp ha)
    rw [Rat.abs_of_nonneg hapos] at habsLower
    have hsum := Rat.add_nonneg hapos hs0
    have hlarge : c / 2 ≤ (a + slope).abs := by
      rw [Rat.abs_of_nonneg hsum]
      grind
    calc
      (c / 2) * M = (c / 2) * v.abs := by rw [hpeak]
      _ ≤ (a + slope).abs * v.abs := Rat.mul_le_mul_of_nonneg_right hlarge Rat.abs_nonneg
      _ = ((a + slope) * v).abs := (absProduct _ _).symm
      _ = (a * v + slope * v).abs := by rw [Rat.add_mul]
      _ ≤ residual := hres

theorem peakTransfer (v node M movement P : Rat)
    (hM : 0 ≤ M) (hmove : movement ≤ 1 / 4)
    (hpeak : v.abs = M) (hnode : (v - node).abs ≤ movement * M + P) :
    (3 / 4) * M ≤ node.abs + P := by
  have triangle : v.abs ≤ (v - node).abs + node.abs := by
    have equal : (v - node) + node = v := by grind
    simpa only [equal] using absSum (v - node) node
  have scale := Rat.mul_le_mul_of_nonneg_right hmove hM
  grind

theorem simultaneousResidualTransfer (a w z wn zn C r dw dz : Rat)
    (ha : a.abs ≤ C) (hdw : 0 ≤ dw)
    (nodeResidual : (a * wn + zn).abs ≤ r)
    (wMovement : (w - wn).abs ≤ dw) (zMovement : (z - zn).abs ≤ dz) :
    (a * w + z).abs ≤ r + C * dw + dz := by
  have first : (a * (w - wn)).abs ≤ C * dw := by
    rw [absProduct]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left wMovement Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_right ha hdw)
  have total : a * w + z = ((a * wn + zn) + a * (w - wn)) + (z - zn) := by grind
  rw [total]
  have sum1 := absSum (a * wn + zn) (a * (w - wn))
  have sum2 := absSum ((a * wn + zn) + a * (w - wn)) (z - zn)
  grind

theorem auxiliaryPeakAbsorb (M Z P C eta : Rat)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (heta : eta ≤ 1 / 4)
    (observed : Z ≤ C * M + P + eta * (M + Z)) :
    Z ≤ (2 * C + 1) * M + 2 * P := by
  have hsum := Rat.add_nonneg hM hZ
  have sharpen := Rat.mul_le_mul_of_nonneg_right heta hsum
  grind

theorem absorbBothPeaks (M Z P c C eta : Rat)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hP : 0 ≤ P)
    (hEta : 0 ≤ eta) (small : eta ≤ 1 / 4)
    (jointSmall : 8 * (C + 1) * eta ≤ c)
    (observedZ : Z ≤ C * M + P + eta * (M + Z))
    (observedM : (c / 2) * M ≤ P + eta * (M + Z)) :
    c * M ≤ 6 * P := by
  have aux := auxiliaryPeakAbsorb M Z P C eta hM hZ small observedZ
  have grow : M + Z ≤ (2 * C + 2) * M + 2 * P := by grind
  have scaled := Rat.mul_le_mul_of_nonneg_left grow hEta
  have cross : eta * (2 * C + 2) ≤ c / 4 := by grind
  have crossM := Rat.mul_le_mul_of_nonneg_right cross hM
  have twice : 2 * eta ≤ 1 / 2 := by grind
  have twiceP := Rat.mul_le_mul_of_nonneg_right twice hP
  grind

theorem reflectionArcCost (L a radius N C : Rat)
    (hL : 0 < L) (hr : 0 < radius) (ha : radius * L = a)
    (scale : L ^ 3 ≤ C * N * a ^ 2) :
    (L + N * radius ^ 2) / radius ^ 2 ≤ (C + 1) * N := by
  have squareL := Rat.mul_pos hL hL
  have squareR : 0 < radius ^ 2 := by
    have product := Rat.mul_pos hr hr
    grind
  have divideOut : (L + N * radius ^ 2) ≤ (C + 1) * N * radius ^ 2 := by
    apply Rat.le_of_mul_le_mul_right _ squareL
    rw [← ha] at scale
    grind
  apply Rat.le_of_mul_le_mul_right _ squareR
  rw [Rat.div_mul_cancel (by grind : radius ^ 2 ≠ 0)]
  exact divideOut

theorem endpointScale (N logRoot R rho : Rat)
    (hlog : 0 < logRoot)
    (reflect : R * N ^ 2 = logRoot)
    (endpoint : rho * logRoot ^ 4 = R) :
    rho * (N ^ 2 * logRoot ^ 3) = 1 := by
  have positive : 0 < logRoot := hlog
  have mulEq : (rho * (N ^ 2 * logRoot ^ 3)) * logRoot = 1 * logRoot := by grind
  apply Rat.le_antisymm
  · exact Rat.le_of_mul_le_mul_right (by rw [mulEq]; exact Rat.le_refl) positive
  · exact Rat.le_of_mul_le_mul_right (by rw [mulEq]; exact Rat.le_refl) positive

theorem middleSlopeCanCancel :
    ((-1 : Rat) * 1 + 1 * 1).abs = 0 ∧ (0 : Rat) < (1 / 2) * (1 : Rat).abs := by
  decide +kernel

theorem quadraticPremiseIsInsufficient :
    (8 : Rat) ^ 2 ≤ 1 * 16 * 2 ^ 2 ∧
      ¬ (((8 + 16 * (1 / 4 : Rat) ^ 2) / (1 / 4 : Rat) ^ 2) ≤ (1 + 1) * 16) := by
  decide +kernel

theorem largeMovementCanLosePeak :
    ((1 - 0 : Rat).abs ≤ 1 * 1) ∧ ¬ ((3 / 4 : Rat) * 1 ≤ (0 : Rat).abs) := by
  decide +kernel

#print axioms absProduct
#print axioms dominatesAbs
#print axioms absBounds
#print axioms absSum
#print axioms smallSlopeGap
#print axioms largeSlopeGap
#print axioms separatedPeak
#print axioms signedSeparatedPeak
#print axioms peakTransfer
#print axioms simultaneousResidualTransfer
#print axioms auxiliaryPeakAbsorb
#print axioms absorbBothPeaks
#print axioms reflectionArcCost
#print axioms endpointScale
#print axioms middleSlopeCanCancel
#print axioms quadraticPremiseIsInsufficient
#print axioms largeMovementCanLosePeak

end WeightedPeaks
