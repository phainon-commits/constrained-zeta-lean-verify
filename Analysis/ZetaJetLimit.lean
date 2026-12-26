import Analysis.ZetaFormula
import Analysis.ZetaLimit

/-! Convergence of iterated coordinate derivatives in the hard-constraint limit. -/
set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace ConstrainedZeta.Hidden

noncomputable section

/-- A convergent jet at zero carries witnesses for the coordinate derivatives
on the open coefficient domain. -/
private def JetsTendsto (U : Finset ℕ) : ℕ → (ℝ → Scalar) → Scalar → Prop
  | 0, F, g => Tendsto (fun t => F t 0) atTop (𝓝 (g 0))
  | k+1, F, g => JetsTendsto U k F g ∧ ∀ i ∈ U, ∃ DF dg,
      (∀ t, Part U i (F t) (DF t)) ∧ Part U i g dg ∧ JetsTendsto U k DF dg

variable {U : Finset ℕ} {k : ℕ} {F A : ℝ → Scalar} {g b : Scalar}

private theorem JetsTendsto.val (h : JetsTendsto U k F g) :
    Tendsto (fun t => F t 0) atTop (𝓝 (g 0)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

private theorem JetsTendsto.mixed_limit (h : JetsTendsto U k F g) (L : List ℕ)
    (hLen : L.length ≤ k) (hL : ∀ i ∈ L, i ∈ U) :
    Tendsto (fun t => mixed L (F t) 0) atTop (𝓝 (mixed L g 0)) := by
  suffices aux : ∀ (R : ℝ → Scalar) (s : Scalar), (∀ t u, Inside U u → R t u = F t u) →
      (∀ u, Inside U u → s u = g u) →
      Tendsto (fun t => mixed L (R t) 0) atTop (𝓝 (mixed L s 0)) from
    aux F g (by intros; rfl) (by intros; rfl)
  induction L generalizing k F g with
  | nil =>
    intro R s hR hs
    have hz : Inside U 0 := by simp [Inside]
    change Tendsto (fun t => R t 0) atTop (𝓝 (s 0))
    rw [hs 0 hz]
    exact h.val.congr fun t => (hR t 0 hz).symm
  | cons i L ih =>
    cases k with
    | zero => simp at hLen
    | succ k =>
      obtain ⟨DF,dg,hF,hg,hDeriv⟩ := h.2 i (hL i (by simp))
      intro R s hR hs
      simp only [mixed]
      exact ih hDeriv (by simpa using hLen) (fun j hj => hL j (by simp [hj])) _ _
        (fun t u hu => ((hF t).congr (hR t) u hu).deriv)
        (fun u hu => (hg.congr hs u hu).deriv)

private theorem JetsTendsto.add (h : JetsTendsto U k F g) (q : JetsTendsto U k A b) :
    JetsTendsto U k (fun t u => F t u + A t u) (fun u => g u + b u) := by
  induction k generalizing F g A b with
  | zero => exact h.val.add q.val
  | succ k ih =>
    refine ⟨ih h.1 q.1, ?_⟩
    intro i hi
    obtain ⟨DF,dg,hF,hg,hDeriv⟩ := h.2 i hi
    obtain ⟨DA,db,hA,hb,qDeriv⟩ := q.2 i hi
    exact ⟨_,_,fun t u hu => (hF t u hu).add (hA t u hu),
      fun u hu => (hg u hu).add (hb u hu), ih hDeriv qDeriv⟩

private theorem JetsTendsto.mul (h : JetsTendsto U k F g) (q : JetsTendsto U k A b) :
    JetsTendsto U k (fun t u => F t u * A t u) (fun u => g u * b u) := by
  induction k generalizing F g A b with
  | zero => exact h.val.mul q.val
  | succ k ih =>
    refine ⟨ih h.1 q.1, ?_⟩
    intro i hi
    obtain ⟨DF,dg,hF,hg,hDeriv⟩ := h.2 i hi
    obtain ⟨DA,db,hA,hb,qDeriv⟩ := q.2 i hi
    refine ⟨_,_,?_,?_,(ih hDeriv q.1).add (ih h.1 qDeriv)⟩
    · intro t u hu
      simpa only [shift_zero, Pi.mul_apply] using! (hF t u hu).mul (hA t u hu)
    · intro u hu
      simpa only [shift_zero, Pi.mul_apply] using! (hg u hu).mul (hb u hu)

private theorem JetsTendsto.exp (h : JetsTendsto U k F g) :
    JetsTendsto U k (fun t u => Real.exp (F t u)) (fun u => Real.exp (g u)) := by
  induction k generalizing F g with
  | zero => exact (Real.continuous_exp.tendsto _).comp h.val
  | succ k ih =>
    refine ⟨ih h.1, ?_⟩
    intro i hi
    obtain ⟨DF,dg,hF,hg,hDeriv⟩ := h.2 i hi
    refine ⟨_,_,?_,?_,(ih h.1).mul hDeriv⟩
    · intro t u hu
      simpa only [shift_zero] using (hF t u hu).exp
    · intro u hu
      simpa only [shift_zero] using (hg u hu).exp

/-- Every iterated coordinate derivative at zero of the logarithm and of the
partition function tends to the corresponding derivative for the pass indicators. -/
theorem tendsto_mixed_zeta {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : Finset ℕ) (r : ℕ → X → ℝ)
    (hrM : ∀ i ∈ U, Measurable (r i)) (hrN : ∀ i ∈ U, ∀ᵐ x ∂μ, 0 ≤ r i x)
    (L : List ℕ) (hL : ∀ i ∈ L, i ∈ U) :
    Tendsto (fun t : ℝ => mixed L (logZ μ U (fun i x => Real.exp (-t * r i x))) 0)
      atTop (𝓝 (mixed L (logZ μ U (fun i x => if r i x = 0 then 1 else 0)) 0)) ∧
    Tendsto (fun t : ℝ => mixed L (Z μ U (fun i x => Real.exp (-t * r i x))) 0)
      atTop (𝓝 (mixed L (Z μ U (fun i x => if r i x = 0 then 1 else 0)) 0)) := by
  let soft (t : ℝ) (i : ℕ) (x : X) := Real.exp (-(max t 0) * r i x)
  let hard (i : ℕ) (x : X) : ℝ := if r i x = 0 then 1 else 0
  have hsoft (t : ℝ) : Admissible μ U (soft t) := by
    refine ⟨fun i hi => Real.measurable_exp.comp (measurable_const.mul (hrM i hi)), ?_⟩
    intro i hi
    filter_upwards [hrN i hi] with x hx
    exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) hx)⟩
  have hhard : Admissible μ U hard := by
    refine ⟨?_, fun i hi => Eventually.of_forall ?_⟩
    · intro i hi
      exact Measurable.ite ((hrM i hi) (measurableSet_singleton (0 : ℝ)))
        measurable_const measurable_const
    · intro x
      by_cases h : r i x = 0 <;> simp [hard,h]
  have hMoment (S : List ℕ) (hS : ∀ i ∈ S, i ∈ U) :
      Tendsto (fun t => moment μ (soft t) S) atTop (𝓝 (moment μ hard S)) := by
    have h := tendsto_integral_exp_neg_residual μ r S
      (fun i hi => hrM i (hS i hi)) (fun i hi => hrN i (hS i hi))
    rw [integral_zero_indicator_eq] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [moment, soft, max_eq_left ht]
  have jet (k : ℕ) (S : List ℕ) (hS : ∀ i ∈ S, i ∈ U) :
      JetsTendsto U k (fun t => jetLog μ U (soft t) S) (jetLog μ U hard S) := by
    induction k generalizing S with
    | zero =>
      change Tendsto (fun t => jetLog μ U (soft t) S 0) atTop (𝓝 (jetLog μ U hard S 0))
      by_cases h : S = []
      · simp [h, jetLog, logZ, denom]
      · simpa [jetLog, h, zetaKernel, denom, moment] using
          tendsto_const_nhds.mul (hMoment S hS)
    | succ k ih =>
      refine ⟨ih S hS, ?_⟩
      intro i hi
      refine ⟨_,_,fun t => jetLog_step μ U (soft t) (hsoft t) S hS i hi,
        jetLog_step μ U hard hhard S hS i hi, ih (i::S) ?_⟩
      simpa only [List.forall_mem_cons] using And.intro hi hS
  have logJet : JetsTendsto U L.length (fun t => logZ μ U (soft t)) (logZ μ U hard) := by
    simpa [jetLog] using jet L.length [] (by simp)
  have expJet : JetsTendsto U L.length (fun t => Z μ U (soft t)) (Z μ U hard) := logJet.exp
  refine ⟨(logJet.mixed_limit L le_rfl hL).congr' ?_, (expJet.mixed_limit L le_rfl hL).congr' ?_⟩ <;>
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht <;> simp [soft, max_eq_left ht]

end
end ConstrainedZeta.Hidden

