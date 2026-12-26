import Analysis.ZetaFormula

/-! Equality of finite coordinate derivative data for ζ and log ζ. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory

noncomputable section

variable {U : Finset ℕ} {k : ℕ} {f g : Scalar}

private theorem same_neg (h : Same U k f g) :
    Same U k (fun u => -f u) (fun u => -g u) := by
  induction k generalizing f g with
  | zero => exact congrArg Neg.neg h.val
  | succ k ih =>
    refine ⟨ih h.1, ?_⟩
    intro i hi
    obtain ⟨df, dg, hf, hg, hfg⟩ := h.2 i hi
    exact ⟨_, _, fun u hu => (hf u hu).neg, fun u hu => (hg u hu).neg, ih hfg⟩

theorem Same.inv (h : Same U k f g)
    (hf : ∀ u, Inside U u → f u ≠ 0) (hg : ∀ u, Inside U u → g u ≠ 0) :
    Same U k (fun u => (f u)⁻¹) (fun u => (g u)⁻¹) := by
  induction k generalizing f g with
  | zero => exact congrArg Inv.inv h.val
  | succ k ih =>
    have hinv := ih h.1 hf hg
    refine ⟨hinv, ?_⟩
    intro i hi
    obtain ⟨df, dg, pf, pg, hfg⟩ := h.2 i hi
    refine ⟨_, _, ?_, ?_, (same_neg hfg).mul (hinv.mul hinv)⟩
    · intro u hu
      have hn : f (shift u i 0) ≠ 0 := by simpa only [shift_zero] using hf u hu
      have hd := (pf u hu).inv hn
      rw [shift_zero, div_eq_mul_inv, ← inv_pow, pow_two] at hd
      exact hd
    · intro u hu
      have hn : g (shift u i 0) ≠ 0 := by simpa only [shift_zero] using hg u hu
      have hd := (pg u hu).inv hn
      rw [shift_zero, div_eq_mul_inv, ← inv_pow, pow_two] at hd
      exact hd

theorem Same.log (h : Same U k f g)
    (hf : ∀ u, Inside U u → f u ≠ 0) (hg : ∀ u, Inside U u → g u ≠ 0) :
    Same U k (fun u => Real.log (f u)) (fun u => Real.log (g u)) := by
  induction k generalizing f g with
  | zero => exact congrArg Real.log h.val
  | succ k ih =>
    refine ⟨ih h.1 hf hg, ?_⟩
    intro i hi
    obtain ⟨df, dg, pf, pg, hfg⟩ := h.2 i hi
    refine ⟨_, _, ?_, ?_, hfg.mul (h.1.inv hf hg)⟩
    · intro u hu
      have hn : f (shift u i 0) ≠ 0 := by simpa only [shift_zero] using hf u hu
      simpa only [shift_zero, div_eq_mul_inv] using (pf u hu).log hn
    · intro u hu
      have hn : g (shift u i 0) ≠ 0 := by simpa only [shift_zero] using hg u hu
      simpa only [shift_zero, div_eq_mul_inv] using (pg u hu).log hn

private theorem same_congr_inside {r s : Scalar} (h : Same U k f g)
    (hr : ∀ u, Inside U u → r u = f u) (hs : ∀ u, Inside U u → s u = g u) :
    Same U k r s := by
  induction k with
  | zero =>
    have h0 : Inside U 0 := by simp [Inside]
    exact (hr _ h0).trans (h.val.trans (hs _ h0).symm)
  | succ k ih =>
    refine ⟨ih h.1, ?_⟩
    intro i hi
    obtain ⟨df, dg, pf, pg, hfg⟩ := h.2 i hi
    exact ⟨df, dg, pf.congr hr, pg.congr hs, hfg⟩

/-- When the derivatives exist, the values of all iterated coordinate
derivatives at the origin determine equality of the finite jets. -/
theorem Same.of_mixed_eq (hf : Same U k f f) (hg : Same U k g g)
    (hm : ∀ L : List ℕ, L.length ≤ k → (∀ i ∈ L, i ∈ U) → mixed L f 0 = mixed L g 0) :
    Same U k f g := by
  induction k generalizing f g with
  | zero => exact hm [] (by simp) (by simp)
  | succ k ih =>
    refine ⟨ih hf.1 hg.1 (fun L hl hL => hm L (Nat.le_succ_of_le hl) hL), ?_⟩
    intro i hi
    obtain ⟨df₁, df₂, pf₁, pf₂, hff⟩ := hf.2 i hi
    obtain ⟨dg₁, dg₂, pg₁, pg₂, hgg⟩ := hg.2 i hi
    let df : Scalar := fun u => deriv (fun t => f (shift u i t)) 0
    let dg : Scalar := fun u => deriv (fun t => g (shift u i t)) 0
    have pf : Part U i f df := by
      intro u hu
      change HasDerivAt _ (deriv (fun t => f (shift u i t)) 0) 0
      rw [(pf₁ u hu).deriv]
      exact pf₁ u hu
    have pg : Part U i g dg := by
      intro u hu
      change HasDerivAt _ (deriv (fun t => g (shift u i t)) 0) 0
      rw [(pg₁ u hu).deriv]
      exact pg₁ u hu
    have hdf : Same U k df df :=
      same_congr_inside hff (fun u hu => (pf₁ u hu).deriv) (fun u hu => (pf₂ u hu).deriv)
    have hdg : Same U k dg dg :=
      same_congr_inside hgg (fun u hu => (pg₁ u hu).deriv) (fun u hu => (pg₂ u hu).deriv)
    refine ⟨df, dg, pf, pg, ih hdf hdg ?_⟩
    intro L hl hL
    exact hm (i :: L) (by simpa only [List.length_cons] using Nat.succ_le_succ hl)
      (List.forall_mem_cons.mpr ⟨hi, hL⟩)

variable {X : Type*} [MeasurableSpace X]

theorem same_Z_iff_same_logZ (μ : Measure X) (U : Finset ℕ) (v v' : ℕ → X → ℝ) (k : ℕ) :
    Same U k (Z μ U v) (Z μ U v') ↔ Same U k (logZ μ U v) (logZ μ U v') := by
  constructor
  · intro h
    have hz (w : ℕ → X → ℝ) (u : Coeff) : Z μ U w u ≠ 0 := (Real.exp_pos _).ne'
    simpa only [Z, Real.log_exp] using h.log (fun u _ => hz v u) (fun u _ => hz v' u)
  · exact Same.exp

/-- All selected mixed derivatives through order k coincide for the
partition functions exactly when they coincide for their logarithms. -/
theorem mixed_Z_eq_iff_mixed_logZ_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (U : Finset ℕ) (v v' : ℕ → X → ℝ) (hv : Admissible μ U v) (hv' : Admissible μ U v')
    (k : ℕ) :
    (∀ L : List ℕ, L.length ≤ k → (∀ i ∈ L, i ∈ U) →
      mixed L (Z μ U v) 0 = mixed L (Z μ U v') 0) ↔
    (∀ L : List ℕ, L.length ≤ k → (∀ i ∈ L, i ∈ U) →
      mixed L (logZ μ U v) 0 = mixed L (logZ μ U v') 0) := by
  obtain ⟨hlv_log, hzv⟩ := matching_jets μ U v v hv hv k (fun _ _ _ => rfl)
  obtain ⟨hlv_log', hzv'⟩ := matching_jets μ U v' v' hv' hv' k (fun _ _ _ => rfl)
  have hlv : Same U k (logZ μ U v) (logZ μ U v) := by
    simpa only [Z, Real.log_exp] using hlv_log
  have hlv' : Same U k (logZ μ U v') (logZ μ U v') := by
    simpa only [Z, Real.log_exp] using hlv_log'
  have he := same_Z_iff_same_logZ μ U v v' k
  exact ⟨fun h => (he.mp (Same.of_mixed_eq hzv hzv' h)).mixed_eq,
    fun h => (he.mpr (Same.of_mixed_eq hlv hlv' h)).mixed_eq⟩

end

end ConstrainedZeta.Hidden

