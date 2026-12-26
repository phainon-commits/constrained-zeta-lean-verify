import Analysis.SlabCube
import Analysis.SlabMixture
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exponential moments and hard pass probabilities of the continuous slab models. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory
open scoped BigOperators
noncomputable section

def residual {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ) (x : Point d) : ℝ :=
  -Real.log (1 - viol c A i x)

private theorem residual_arg_pos {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) : 0 < 1 - viol c A i x := by
  linarith [viol_le_rho c A i x, rho_lt_one N]

theorem continuous_residual {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ) :
    Continuous (residual c A i) := by
  exact ((continuous_const.sub (viol_lipschitz c A i).continuous).log
    (fun x => (residual_arg_pos c A i x).ne')).neg

theorem residual_nonneg {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) : 0 ≤ residual c A i x :=
  neg_nonneg.mpr (Real.log_nonpos (residual_arg_pos c A i x).le
    (by linarith [viol_nonneg c A i x]))

theorem one_sub_exp_neg_residual {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) : 1 - Real.exp (-residual c A i x) = viol c A i x := by
  rw [residual, neg_neg, Real.exp_log (residual_arg_pos c A i x)]
  ring

def heat {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (t : ℕ → ℝ) (i : ℕ)
    (x : Point d) : ℝ :=
  Real.exp (-t i * residual c A i x)

theorem continuous_heat {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (t : ℕ → ℝ) (i : ℕ) :
    Continuous (heat c A t i) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_residual c A i))

theorem heat_nonneg {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (t : ℕ → ℝ) (i : ℕ)
    (x : Point d) : 0 ≤ heat c A t i x :=
  (Real.exp_pos _).le

theorem heat_le_one {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (t : ℕ → ℝ) (i : ℕ)
    (x : Point d) (ht : 0 ≤ t i) : heat c A t i x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (residual_nonneg c A i x))

private theorem continuous_slab_eval {N : ℕ} (A : Fin N → Labels) (i : ℕ) :
    Continuous (slab A i) := by
  have h : LipschitzWith 1 (slab A i) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using slab_lipschitz A i x y
  exact h.continuous

/-- Extend the heat observation to all real coordinate vectors, keeping its
logarithm argument positive even away from the range of the construction. -/
private def heatProfile (N : ℕ) (L : List (ℕ × ℝ)) (w : ℕ → ℝ) : ℝ :=
  (L.map fun p => Real.exp (-p.2 * -Real.log (max (1 - rho N) (1 - w p.1)))).prod

private theorem continuous_heatProfile (N : ℕ) (L : List (ℕ × ℝ)) :
    Continuous (heatProfile N L) := by
  apply continuous_list_prod
  intro p _
  refine Real.continuous_exp.comp (continuous_const.mul (Continuous.neg (?_)))
  exact (continuous_const.max (continuous_const.sub (continuous_apply p.1))).log
    (fun w => ne_of_gt (lt_of_lt_of_le (sub_pos.mpr (rho_lt_one N)) (le_max_left _ _)))

private theorem heatProfile_congr (N : ℕ) (L : List (ℕ × ℝ)) (u v : ℕ → ℝ)
    (h : ∀ i ∈ (L.map Prod.fst).toFinset, u i = v i) :
    heatProfile N L u = heatProfile N L v := by
  unfold heatProfile
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  rw [h p.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))]

private theorem heat_prod_cube {d N : ℕ} (c : Fin d) (A : Fin N → Labels)
    (L : List (ℕ × ℝ)) :
    (∫ x, (L.map (fun p => heat c A (fun _ => p.2) p.1 x)).prod ∂uniformCube d) =
      ∫ y in Set.Icc (0 : ℝ) 1, heatProfile N L (fun i => slab A i y) := by
  have hf : Continuous (fun y => heatProfile N L (fun i => slab A i y)) :=
    (continuous_heatProfile N L).comp (continuous_pi (fun i => continuous_slab_eval A i))
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (cube_integral c _ hf.measurable)
  unfold heatProfile
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  have hb : 1 - rho N ≤ 1 - slab A p.1 (x c) := by
    linarith [slab_le_rho A p.1 (x c)]
  simp only [heat, residual, viol, max_eq_right hb]

/-- Each factor can use its own temperature, even at a repeated label. -/
theorem integral_heat_factors_eq {d N : ℕ} (c : Fin d) (A B : Fin N → Labels)
    (L : List (ℕ × ℝ))
    (hAB : ∀ f : Labels → ℝ,
      (∑ j, f (A j ∩ (L.map Prod.fst).toFinset)) =
        ∑ j, f (B j ∩ (L.map Prod.fst).toFinset)) :
    (∫ x, (L.map (fun p => heat c A (fun _ => p.2) p.1 x)).prod ∂uniformCube d) =
      ∫ x, (L.map (fun p => heat c B (fun _ => p.2) p.1 x)).prod ∂uniformCube d := by
  rw [heat_prod_cube c A L, heat_prod_cube c B L]
  exact integral_slab_eq_of_marginal A B (L.map Prod.fst).toFinset (heatProfile N L)
    (continuous_heatProfile N L) (heatProfile_congr N L) hAB

/-- The temperature can vary by label, and the list can repeat labels. -/
theorem integral_heat_prod_eq {d N : ℕ} (c : Fin d) (A B : Fin N → Labels)
    (t : ℕ → ℝ) (L : List ℕ)
    (hAB : ∀ f : Labels → ℝ,
      (∑ j, f (A j ∩ L.toFinset)) = ∑ j, f (B j ∩ L.toFinset)) :
    (∫ x, (L.map (fun i => heat c A t i x)).prod ∂uniformCube d) =
      ∫ x, (L.map (fun i => heat c B t i x)).prod ∂uniformCube d := by
  have hfst : ((L.map (fun i => (i, t i))).map Prod.fst) = L := by
    simp [List.map_map, Function.comp_def]
  have h := integral_heat_factors_eq c A B (L.map (fun i => (i, t i))) (by simpa [hfst] using hAB)
  simpa only [List.map_map, Function.comp_def, heat] using h

/-- For nonempty selections, only platforms with no selected failed label
contribute to the hard pass probability of the cube model. -/
theorem integral_viol_hard {d N : ℕ} (c : Fin d) (A : Fin N → Labels)
    (I : Labels) (hI : I.Nonempty) :
    (∫ x, {x : Point d | ∀ i ∈ I, viol c A i x = 0}.indicator
      (fun _ => (1 : ℝ)) x ∂uniformCube d) =
      rho N * ∑ j, if Disjoint I (A j) then (1 : ℝ) else 0 := by
  have hm : IsClosed {y : ℝ | ∀ i ∈ I, slab A i y = 0} := by
    rw [show {y : ℝ | ∀ i ∈ I, slab A i y = 0} =
      ⋂ i : ℕ, ⋂ _ : i ∈ I, {y : ℝ | slab A i y = 0} by ext y; simp]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_slab_eval A i) continuous_const
  let f := {y : ℝ | ∀ i ∈ I, slab A i y = 0}.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hm.measurableSet
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    ((cube_integral c f hf).trans (integral_slab_hard A I hI))
  by_cases hx : ∀ i ∈ I, slab A i (x c) = 0
  · have hv : x ∈ {x : Point d | ∀ i ∈ I, viol c A i x = 0} := hx
    have hs : x c ∈ {y : ℝ | ∀ i ∈ I, slab A i y = 0} := hx
    simp [f, Set.indicator_of_mem hv, Set.indicator_of_mem hs]
  · have hv : x ∉ {x : Point d | ∀ i ∈ I, viol c A i x = 0} := hx
    have hs : x c ∉ {y : ℝ | ∀ i ∈ I, slab A i y = 0} := hx
    simp [f, Set.indicator_of_notMem hv, Set.indicator_of_notMem hs]

end
end ConstrainedZeta.Hidden



