import Analysis.EndpointLayer

/-! A dyadic level set carrying a prescribed fraction of the mean. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory

private noncomputable def a6Step (h : ℝ) (j : ℕ) : ℝ := h / (2 : ℝ) ^ j

private theorem a6_step_pos {h : ℝ} (hh : 0 < h) (j : ℕ) : 0 < a6Step h j :=
  div_pos hh (by positivity)

private theorem a6_step_add (h : ℝ) (j : ℕ) : a6Step h (j + 1) + a6Step h (j + 1) = a6Step h j := by
  unfold a6Step
  rw [pow_succ]
  field_simp
  ring

private theorem a6_point_bound {h g : ℝ} (hh : 0 < h) (hg : g ≤ h) (N : ℕ) :
    g ≤ a6Step h N + ∑ j ∈ Finset.range N,
      if a6Step h (j + 1) ≤ g then a6Step h (j + 1) else 0 := by
  induction N with
  | zero => simpa [a6Step] using hg
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hN : a6Step h (N + 1) ≤ g
    · rw [if_pos hN]
      linarith [a6_step_add h N]
    · rw [if_neg hN, add_zero]
      apply (lt_of_not_ge hN).le.trans
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      · exact (a6_step_pos hh _).le
      · exact le_rfl

private theorem a6_weight_sum {h Δ : ℝ} (hh : 0 < h) (hp : 0 < Δ) (N : ℕ) :
    (∑ j ∈ Finset.range N, a6Step h (j + 1) * ((j + 1 : ℝ) / (2 * (h / Δ)))) =
      Δ - Δ * (N + 2 : ℝ) / (2 : ℝ) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [a6Step, Nat.cast_succ, pow_succ]
    field_simp [hh.ne', hp.ne']
    ring

private theorem a6_small_tail {h Δ : ℝ} (hp : 0 < Δ) {N : ℕ} (hn : 2 * (h / Δ) ≤ N) :
    a6Step h N < Δ * (N + 2 : ℝ) / (2 : ℝ) ^ (N + 1) := by
  have hN : 2 * h ≤ (N : ℝ) * Δ :=
    (div_le_iff₀ hp).mp (by simpa only [mul_div_assoc] using hn)
  calc
    a6Step h N = (2 * h) / (2 : ℝ) ^ (N + 1) := by
      rw [a6Step, pow_succ]
      field_simp
    _ < _ := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith)

/-- Some dyadic lower threshold of a bounded nonnegative function has a large upper tail. -/
theorem dyadic_hit {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {g : Ω → ℝ} (hm : Measurable g) {h Δ : ℝ} (hh : 0 < h) (hp : 0 < Δ)
    (hb : ∀ a, g a ∈ Set.Icc (0 : ℝ) h) (hi : Δ ≤ ∫ a, g a ∂π)
    {N : ℕ} (hn : 2 * (h / Δ) ≤ N) :
    ∃ j ∈ Finset.range N, (j + 1 : ℝ) / (2 * (h / Δ)) ≤ π.real {a | h / 2 ^ (j + 1) ≤ g a} := by
  let s (j : ℕ) : Set Ω := {a | a6Step h (j + 1) ≤ g a}
  let w (j : ℕ) : Ω → ℝ := (s j).indicator (fun _ => a6Step h (j + 1))
  let W (a : Ω) : ℝ := ∑ j ∈ Finset.range N, w j a
  have hs (j : ℕ) : MeasurableSet (s j) := measurableSet_le measurable_const hm
  have hwInt (j : ℕ) : Integrable (w j) π := (integrable_const _).indicator (hs j)
  have hw (j : ℕ) : (∫ a, w j a ∂π) = a6Step h (j + 1) * π.real (s j) := by
    simpa only [w, smul_eq_mul, mul_comm] using
      (integral_indicator_const (μ := π) (a6Step h (j + 1)) (hs j))
  have hW : Integrable W π := integrable_finsetSum _ fun j _ => hwInt j
  have hWsum : (∫ a, W a ∂π) = ∑ j ∈ Finset.range N, a6Step h (j + 1) * π.real (s j) := by
    rw [show W = _ from rfl, integral_finsetSum _ (fun j _ => hwInt j)]
    simp only [hw]
  have hdom (a : Ω) : g a ≤ a6Step h N + W a := by
    simpa only [W, w, s, Set.indicator, Set.mem_ofPred_eq] using a6_point_bound hh (hb a).2 N
  have hg : Integrable g π := by
    apply Integrable.of_bound hm.aestronglyMeasurable h
    exact Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb a).1]
      exact (hb a).2
  have hmean : (∫ a, g a ∂π) ≤ a6Step h N + ∑ j ∈ Finset.range N, a6Step h (j + 1) * π.real (s j) :=
    calc
      _ ≤ ∫ a, a6Step h N + W a ∂π := integral_mono hg ((integrable_const _).add hW) hdom
      _ = _ := by rw [integral_add (integrable_const _) hW, hWsum, integral_const, probReal_univ, one_smul]
  by_contra hmiss
  have hprob (j : ℕ) (hj : j ∈ Finset.range N) :
      π.real (s j) ≤ (j + 1 : ℝ) / (2 * (h / Δ)) :=
    (lt_of_not_ge fun hj' => hmiss ⟨j, hj, hj'⟩).le
  have hsum : (∑ j ∈ Finset.range N, a6Step h (j + 1) * π.real (s j)) ≤
      ∑ j ∈ Finset.range N, a6Step h (j + 1) * ((j + 1 : ℝ) / (2 * (h / Δ))) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hprob j hj) (a6_step_pos hh _).le
  rw [a6_weight_sum hh hp] at hsum
  linarith [a6_small_tail hp hn]

/-- The dyadic level-set bound also holds for an almost-everywhere measurable function. -/
theorem dyadic_hit_ae {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {g : Ω → ℝ} (hm : AEMeasurable g π) {h Δ : ℝ} (hh : 0 < h) (hp : 0 < Δ)
    (hb : ∀ a, g a ∈ Set.Icc (0 : ℝ) h) (hi : Δ ≤ ∫ a, g a ∂π)
    {N : ℕ} (hn : 2 * (h / Δ) ≤ N) :
    ∃ j ∈ Finset.range N, (j + 1 : ℝ) / (2 * (h / Δ)) ≤ π.real {a | h / 2 ^ (j + 1) ≤ g a} := by
  let G (a : Ω) : ℝ := max 0 (min h (hm.mk g a))
  have hG : Measurable G := measurable_const.max (measurable_const.min hm.measurable_mk)
  have hGb (a : Ω) : G a ∈ Set.Icc (0 : ℝ) h :=
    ⟨le_max_left _ _, max_le hh.le (min_le_left _ _)⟩
  have heq : g =ᵐ[π] G := hm.ae_eq_mk.mono fun a ha => by
    change g a = max 0 (min h (hm.mk g a))
    rw [← ha, min_eq_right (hb a).2, max_eq_right (hb a).1]
  have hGi : Δ ≤ ∫ a, G a ∂π := by rw [← integral_congr_ae heq]; exact hi
  obtain ⟨j, hj, hprob⟩ := dyadic_hit π hG hh hp hGb hGi hn
  refine ⟨j, hj, ?_⟩
  have hset : {a | h / 2 ^ (j + 1) ≤ g a} =ᵐ[π] {a | h / 2 ^ (j + 1) ≤ G a} := by
    filter_upwards [heq] with a ha
    change (h / 2 ^ (j + 1) ≤ g a) = (h / 2 ^ (j + 1) ≤ G a)
    rw [ha]
  simpa only [Measure.real, measure_congr hset] using hprob

end ConstrainedZeta.Hidden.Endpoint
