import Analysis.A5Integer

set_option autoImplicit false
open ConstrainedZeta.Hidden.Endpoint MeasureTheory Set

example : fullRangePair 1 2 (Real.sqrt 3 - 1) :=
  (A5_one a5_sqrt_root.1.1 a5_sqrt_root.1.2).mpr le_rfl

example : fullRangePair 1 2 (7/10) := by
  rw [A5_one (by norm_num) (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

example : ¬ fullRangePair 1 2 (3/4) := by
  rw [A5_one (by norm_num) (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

example : fullRangePair 2 2 (1/4) := by
  have h := (A5Table.test_iff (k := 2) (n := 1) (q := 4)
    (by decide) (by decide) (by decide)).mpr (by decide +kernel)
  simpa using h

example : ¬ fullRangePair 2 2 (1/2) := by
  have h := (A5Table.test_iff (k := 2) (n := 1) (q := 2)
    (by decide) (by decide) (by decide)).not.mpr (by decide +kernel)
  simpa using h

example : ∀ L : ℝ, 0 < L →
    ¬ ENNReal.ofReal (1/L) • volume.restrict (Icc (0:ℝ) 1) ≤ Measure.dirac 0 := by
  intro L hL h
  have h' := Measure.le_iff.mp h (Ioo 0 1) measurableSet_Ioo
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Icc_self, Real.volume_Ioo,
      Measure.dirac_apply' _ measurableSet_Ioo] at h'
  simp at h'
  exact hL.not_ge h'

example : ¬ A5Table.bracket 1 206053984011465 := by decide +kernel
example : ¬ A5Table.bracket 64 1208683320979 := by decide +kernel

example : A5Table.certified 1 206053984011466 := A5Table.order1
example : A5Table.certified 2 121950170457316 := A5Table.order2
example : A5Table.certified 4 59452018022533 := A5Table.order4
example : A5Table.certified 8 25331687235526 := A5Table.order8
example : A5Table.certified 16 9796621673826 := A5Table.order16
example : A5Table.certified 32 3531167651416 := A5Table.order32
example : A5Table.certified 64 1208683320978 := A5Table.order64
