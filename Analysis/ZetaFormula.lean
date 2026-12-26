import Analysis.ZetaJets

/-! Volume 2A §1. Differentiation takes place on the open ℓ¹ ball.
Coordinates are selected by a list, with no distinctness assumption. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (U : Finset ℕ) (v : ℕ → X → ℝ)

structure Admissible : Prop where
  meas : ∀ j ∈ U, Measurable (v j)
  bound : ∀ j ∈ U, ∀ᵐ x ∂μ, v j x ∈ Set.Icc (0:ℝ) 1

def moment (L : List ℕ) := ∫ x, (L.map (fun j => v j x)).prod ∂μ

def jetLog (L : List ℕ) : Scalar :=
  if L = [] then logZ μ U v else zetaKernel μ U v L

theorem jetLog_step (hv : Admissible μ U v) (S : List ℕ) (hS : ∀ i ∈ S, i ∈ U)
    (i : ℕ) (hi : i ∈ U) : Part U i (jetLog μ U v S) (jetLog μ U v (i::S)) := by
  intro u hu
  by_cases hs : S = []
  · subst S
    simpa only [jetLog, if_true, List.cons_ne_nil, if_false] using
      hasDerivAt_logZ_shift μ U v hv.meas hv.bound u hu i hi
  · simpa only [jetLog, hs, List.cons_ne_nil, if_false] using
      hasDerivAt_zetaKernel_shift μ U v hv.meas hv.bound u hu i hi S hs hS

theorem mixed_logZ (hv : Admissible μ U v) (L : List ℕ) (hne : L ≠ [])
    (hL : ∀ i ∈ L, i ∈ U) (u : Coeff) (hu : Inside U u) :
    mixed L (fun a => Real.log (Z μ U v a)) u = zetaKernel μ U v L u := by
  have h := mixed_chain (jetLog μ U v) (jetLog_step μ U v hv) L hL [] (by simp)
    (fun a => Real.log (Z μ U v a)) (by intros; simp [Z,jetLog]) u hu
  have hn : L.reverse ≠ [] := by simpa using hne
  simpa [jetLog,hn,zetaKernel,List.map_reverse,List.prod_reverse] using h

/-- The normalized derivative, including the convention D_empty = 1. -/
def observable (L : List ℕ) : ℝ :=
  if L = [] then 1 else mixed L (fun a => Real.log (Z μ U v a)) 0 /
    ((L.length - 1).factorial : ℝ)

theorem derivative_formula (hv : Admissible μ U v) (L : List ℕ)
    (hL : ∀ i ∈ L, i ∈ U) :
    observable μ U v L = moment μ v L := by
  by_cases h : L = []
  · subst L
    simp [observable,moment]
  rw [observable,if_neg h,mixed_logZ μ U v hv L h hL 0 (by simp [Inside])]
  have hp : (((L.length - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp [zetaKernel,denom,moment,hp]

theorem matching_jets (v' : ℕ → X → ℝ) (hv : Admissible μ U v) (hw : Admissible μ U v')
    (k : ℕ) (h : ∀ L : List ℕ, (∀ i ∈ L, i ∈ U) → L.length ≤ k →
       moment μ v L = moment μ v' L) :
    Same U k (fun u => Real.log (Z μ U v u)) (fun u => Real.log (Z μ U v' u)) ∧
    Same U k (Z μ U v) (Z μ U v') := by
  have aux (m : ℕ) (S : List ℕ) (hs : ∀ i ∈ S, i ∈ U) (hl : S.length + m ≤ k) :
      Same U m (jetLog μ U v S) (jetLog μ U v' S) := by
    induction m generalizing S with
    | zero =>
      change jetLog μ U v S 0 = jetLog μ U v' S 0
      by_cases hn : S = []
      · simp [hn,jetLog,logZ,denom]
      · have H := h S hs (by omega)
        simp only [jetLog, if_neg hn, zetaKernel]
        simpa [moment,denom] using congrArg
          (fun y => ((S.length - 1).factorial : ℝ) * y) H
    | succ n ih =>
      refine ⟨ih S hs (by omega), ?_⟩
      intro i hi
      refine ⟨_,_,jetLog_step μ U v hv S hs i hi,jetLog_step μ U v' hw S hs i hi,?_⟩
      exact ih (i::S) (by simp only [List.forall_mem_cons]; exact ⟨hi,hs⟩)
        (by simp only [List.length_cons]; omega)
  have hl : Same U k (logZ μ U v) (logZ μ U v') := by
    simpa [jetLog] using aux k [] (by simp) (by simp)
  exact ⟨by simpa [Z] using hl, hl.exp⟩

end
end ConstrainedZeta.Hidden
