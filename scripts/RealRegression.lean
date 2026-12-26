import Analysis.RealExtremum

open Set ConstrainedZeta.Vol03.RealExtremum

-- A genuine root has the advertised value and strictly improves on both endpoints
-- and on a distinct interior point that ties with the right endpoint.
example : ∃! r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧
    (∀ a ∈ Icc (0 : ℝ) 1, r2Quotient a ≤ r2Quotient r) := by
  obtain ⟨r, hr, _, _, hleft, hright, hvalue, hvalleft, hvalright, hmax, hunique⟩ :=
    r2_all_real_extremum
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hzero : r2Quotient (0 : ℝ) = 0 := by
    norm_num [r2Quotient, r2Numerator, r2Denominator]
  have hhalf : r2Quotient (1 / 2 : ℝ) = 1 / 3 := by
    norm_num [r2Quotient, r2Numerator, r2Denominator]
  have hone : r2Quotient (1 : ℝ) = 1 / 3 := by
    norm_num [r2Quotient, r2Numerator, r2Denominator]
  have hzero_lt : r2Quotient 0 < r2Quotient r := by rw [hzero, hvalue]; linarith
  have hhalf_lt : r2Quotient (1 / 2) < r2Quotient r := by rw [hhalf, hvalue]; linarith
  have hone_lt : r2Quotient 1 < r2Quotient r := by rw [hone, hvalue]; linarith
  refine ⟨r, ⟨hr', hmax⟩, ?_⟩
  intro s hs
  exact (hunique s hs.1).mp (le_antisymm (hmax s hs.1) (hs.2 r hr'))

-- This incorrect universal monotonicity claim would miss the strict interior maximum.
example : ¬ MonotoneOn r2Quotient (Icc (0 : ℝ) 1) := by
  obtain ⟨r, hr, _, _, _, _, hvalue, hvalleft, _, _, _⟩ := r2_all_real_extremum
  have hone : r2Quotient (1 : ℝ) = 1 / 3 := by
    norm_num [r2Quotient, r2Numerator, r2Denominator]
  intro hmono
  have h := hmono ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr (by norm_num)) hr.2.le
  rw [hone, hvalue] at h
  linarith
