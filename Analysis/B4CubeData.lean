import Analysis.B4CubeMixture
import Analysis.ContinuousHidden

/-! Heat tests, hard pass tests and analytic ζ jets of the grid models. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {d q N k : ℕ} {U : Labels}

def gridResidual (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d) : ℝ :=
  -Real.log (1 - cubeViol hc A i x)

private theorem gridResidual_arg_pos (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) : 0 < 1 - cubeViol hc A i x := by
  linarith [cubeViol_le_rho hc A i x, rho_lt_one q]

theorem continuous_gridResidual (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) :
    Continuous (gridResidual hc A i) :=
  ((continuous_const.sub (cubeViol_lipschitz hc A i).continuous).log
    (fun x => (gridResidual_arg_pos hc A i x).ne')).neg

theorem gridResidual_nonneg (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) : 0 ≤ gridResidual hc A i x :=
  neg_nonneg.mpr (Real.log_nonpos (gridResidual_arg_pos hc A i x).le
    (by linarith [cubeViol_nonneg hc A i x]))

theorem one_sub_exp_neg_gridResidual (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) : 1 - Real.exp (-gridResidual hc A i x) = cubeViol hc A i x := by
  rw [gridResidual, neg_neg, Real.exp_log (gridResidual_arg_pos hc A i x)]
  ring

def gridHeat (hc : N ≤ q ^ d) (A : Fin N → Labels) (t : ℕ → ℝ) (i : ℕ) (x : Point d) : ℝ :=
  Real.exp (-t i * gridResidual hc A i x)

theorem admissible_gridHeat (hc : N ≤ q ^ d) (A : Fin N → Labels) (t : ℕ → ℝ)
    (ht : ∀ i ∈ U, 0 ≤ t i) : Admissible (uniformCube d) U (gridHeat hc A t) := by
  refine ⟨fun i _ => (Real.continuous_exp.comp
    (continuous_const.mul (continuous_gridResidual hc A i))).measurable, ?_⟩
  intro i hi
  exact Eventually.of_forall fun x => ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht i hi))
      (gridResidual_nonneg hc A i x))⟩

/-- Clamp the logarithm argument to extend the heat observation continuously
to every real coordinate vector. The clamp is inactive on both grid models. -/
private def gridHeatProfile (q : ℕ) (L : List (ℕ × ℝ)) (w : ℕ → ℝ) : ℝ :=
  (L.map fun p => Real.exp (-p.2 * -Real.log (max (1 - rho q) (1 - w p.1)))).prod

private theorem continuous_gridHeatProfile (q : ℕ) (L : List (ℕ × ℝ)) :
    Continuous (gridHeatProfile q L) := by
  apply continuous_list_prod
  intro p _
  refine Real.continuous_exp.comp (continuous_const.mul (Continuous.neg (?_)))
  exact (continuous_const.max (continuous_const.sub (continuous_apply p.1))).log
    (fun w => ne_of_gt (lt_of_lt_of_le (sub_pos.mpr (rho_lt_one q)) (le_max_left _ _)))

private theorem gridHeatProfile_congr (q : ℕ) (L : List (ℕ × ℝ)) (u v : ℕ → ℝ)
    (h : ∀ i ∈ (L.map Prod.fst).toFinset, u i = v i) :
    gridHeatProfile q L u = gridHeatProfile q L v := by
  unfold gridHeatProfile
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  rw [h p.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))]

private theorem gridHeatProfile_eval (hc : N ≤ q ^ d) (A : Fin N → Labels)
    (L : List (ℕ × ℝ)) (x : Point d) :
    gridHeatProfile q L (fun i => cubeViol hc A i x) =
      (L.map (fun p => gridHeat hc A (fun _ => p.2) p.1 x)).prod := by
  unfold gridHeatProfile
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  have hb : 1 - rho q ≤ 1 - cubeViol hc A p.1 x :=
    sub_le_sub_left (cubeViol_le_rho hc A p.1 x) 1
  simp only [gridHeat, gridResidual, max_eq_right hb]

/-- Every factor has an independent real temperature, including factors
that refer to the same label. -/
theorem integral_gridHeat_factors_eq (hc : N ≤ q ^ d) (A B : Fin N → Labels)
    (L : List (ℕ × ℝ))
    (hAB : ∀ f : Labels → ℝ,
      (∑ j, f (A j ∩ (L.map Prod.fst).toFinset)) =
        ∑ j, f (B j ∩ (L.map Prod.fst).toFinset)) :
    (∫ x, (L.map (fun p => gridHeat hc A (fun _ => p.2) p.1 x)).prod ∂uniformCube d) =
      ∫ x, (L.map (fun p => gridHeat hc B (fun _ => p.2) p.1 x)).prod ∂uniformCube d := by
  simpa only [gridHeatProfile_eval] using
    integral_cubeViol_eq_of_marginal hc A B (L.map Prod.fst).toFinset (gridHeatProfile q L)
      (continuous_gridHeatProfile q L) (gridHeatProfile_congr q L) hAB

theorem integral_gridHeat_prod_eq (hc : N ≤ q ^ d) (A B : Fin N → Labels)
    (t : ℕ → ℝ) (L : List ℕ)
    (hAB : ∀ f : Labels → ℝ, (∑ j, f (A j ∩ L.toFinset)) = ∑ j, f (B j ∩ L.toFinset)) :
    moment (uniformCube d) (gridHeat hc A t) L =
      moment (uniformCube d) (gridHeat hc B t) L := by
  have hfst : ((L.map (fun i => (i, t i))).map Prod.fst) = L := by
    simp [List.map_map, Function.comp_def]
  have h := integral_gridHeat_factors_eq hc A B (L.map (fun i => (i, t i)))
    (by simpa [hfst] using hAB)
  simpa only [moment, List.map_map, Function.comp_def, gridHeat] using h

theorem gridHeat_moment_limit (hc : N ≤ q ^ d) (A : Fin N → Labels) (L : List ℕ) :
    Tendsto (fun t : ℝ => moment (uniformCube d) (gridHeat hc A (fun _ => t)) L)
      atTop (𝓝 (moment (uniformCube d) (zeroWeight (gridResidual hc A)) L)) := by
  have h := tendsto_integral_exp_neg_residual (uniformCube d) (gridResidual hc A) L
    (fun i _ => (continuous_gridResidual hc A i).measurable)
    (fun i _ => Eventually.of_forall (gridResidual_nonneg hc A i))
  rw [integral_zero_indicator_eq] at h
  simpa only [moment, gridHeat, zeroWeight] using h

/-- The two grid constructions have exactly equal low-order continuous
marginals and equal ζ data in both soft and hard pass tests. -/
structure GridData (U : Labels) (k : ℕ) (hc : N ≤ q ^ d) (A B : Fin N → Labels) : Prop where
  continuousA : ∀ i, Continuous (gridResidual hc A i)
  continuousB : ∀ i, Continuous (gridResidual hc B i)
  nonnegA : ∀ i x, 0 ≤ gridResidual hc A i x
  nonnegB : ∀ i x, 0 ≤ gridResidual hc B i x
  violA : ∀ i x, 1 - Real.exp (-gridResidual hc A i x) = cubeViol hc A i x
  violB : ∀ i x, 1 - Real.exp (-gridResidual hc B i x) = cubeViol hc B i x
  soft : ∀ t : ℕ → ℝ, (∀ i ∈ U, 0 ≤ t i) →
    Agree U k (gridHeat hc A t) (gridHeat hc B t)
  hard : Agree U k (zeroWeight (gridResidual hc A)) (zeroWeight (gridResidual hc B))
  factors : ∀ L : List (ℕ × ℝ), (∀ i ∈ L.map Prod.fst, i ∈ U) → L.length ≤ k →
    (∫ x, (L.map (fun p => gridHeat hc A (fun _ => p.2) p.1 x)).prod ∂uniformCube d) =
      ∫ x, (L.map (fun p => gridHeat hc B (fun _ => p.2) p.1 x)).prod ∂uniformCube d
  joint : ∀ I : Labels, I ⊆ U → I.card ≤ k →
    ∀ F : (ℕ → ℝ) → ℝ, Continuous F →
      (∀ x y, (∀ i ∈ I, x i = y i) → F x = F y) →
      (∫ x, F (fun i => cubeViol hc A i x) ∂uniformCube d) =
        ∫ x, F (fun i => cubeViol hc B i x) ∂uniformCube d

theorem grid_data (hc : N ≤ q ^ d) (A B : Fin N → Labels)
    (hAB : ∀ I : Labels, I.card ≤ k →
      ∀ f : Labels → ℝ, (∑ j, f (A j ∩ I)) = ∑ j, f (B j ∩ I)) :
    GridData U k hc A B := by
  refine ⟨continuous_gridResidual hc A, continuous_gridResidual hc B,
    gridResidual_nonneg hc A, gridResidual_nonneg hc B,
    one_sub_exp_neg_gridResidual hc A, one_sub_exp_neg_gridResidual hc B, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply agree_of_moments (admissible_gridHeat hc A t ht) (admissible_gridHeat hc B t ht)
    exact fun L _ hL => integral_gridHeat_prod_eq hc A B t L
      (hAB L.toFinset (L.toFinset_card_le.trans hL))
  · apply agree_of_moments
      (admissible_zero _ _ (fun i _ => (continuous_gridResidual hc A i).measurable))
      (admissible_zero _ _ (fun i _ => (continuous_gridResidual hc B i).measurable))
    intro L _ hL
    have h : (fun t : ℝ => moment (uniformCube d) (gridHeat hc A (fun _ => t)) L) =
        (fun t : ℝ => moment (uniformCube d) (gridHeat hc B (fun _ => t)) L) :=
      funext fun t => integral_gridHeat_prod_eq hc A B (fun _ => t) L
        (hAB L.toFinset (L.toFinset_card_le.trans hL))
    have ha := gridHeat_moment_limit hc A L
    rw [h] at ha
    exact tendsto_nhds_unique ha (gridHeat_moment_limit hc B L)
  · intro L _ hL
    apply integral_gridHeat_factors_eq hc A B L
    exact hAB _ ((L.map Prod.fst).toFinset_card_le.trans (by simpa using hL))
  · intro I _ hI F hF hdep
    exact integral_cubeViol_eq_of_marginal hc A B I F hF hdep (hAB I hI)

end
end ConstrainedZeta.Hidden
