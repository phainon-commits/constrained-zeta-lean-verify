import Analysis.B4CubeGeometry
import Mathlib.MeasureTheory.Group.Integral

/-! Equal block counts on selected labels preserve every continuous selected
marginal of the equal-radius cell model. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory
noncomputable section

variable {d q N : ℕ}

private def cubeContribution (q : ℕ) (F : (ℕ → ℝ) → ℝ) (D : Labels) (y : Point d) : ℝ :=
  F (cubeLocal q D (dist y 0)) - F (fun _ => rho q / 2)

private theorem cubeContribution_eq_zero (F : (ℕ → ℝ) → ℝ) (D : Labels) {y : Point d}
    (hy : rho q ≤ dist y 0) : cubeContribution q F D y = 0 := by
  have h : cubeLocal q D (dist y 0) = fun _ => rho q / 2 := by
    funext i
    unfold cubeLocal
    rw [bump_dist_eq_zero hy, mul_zero, add_zero, mul_one]
  rw [cubeContribution, h, sub_self]

private theorem continuous_cubeContribution (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (D : Labels) : Continuous (cubeContribution (d := d) q F D) := by
  refine (hF.comp (continuous_pi fun i => ?_)).sub continuous_const
  unfold cubeLocal bump
  fun_prop

private theorem dist_sub_zero (x a : Point d) : dist (x - a) 0 = dist x a := by
  simp [dist_eq_norm]

private theorem cube_mixture_pointwise (hc : N ≤ q ^ d) (A : Fin N → Labels) (I : Labels)
    (F : (ℕ → ℝ) → ℝ)
    (hI : ∀ u v : ℕ → ℝ, (∀ i ∈ I, u i = v i) → F u = F v) (x : Point d) :
    F (fun i => cubeViol hc A i x) =
      F (fun _ => rho q / 2) +
        ∑ j, cubeContribution q F (A j ∩ I) (x - gridCenter hc j) := by
  classical
  by_cases h : ∃ j, dist x (gridCenter hc j) < rho q
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · have hlocal : F (fun i => cubeViol hc A i x) =
          F (cubeLocal q (A j ∩ I) (dist x (gridCenter hc j))) := by
        apply hI
        intro i hi
        rw [cubeViol_eq_active hc A i x j hj]
        simp [cubeLocal, hi]
      rw [hlocal]
      unfold cubeContribution
      rw [dist_sub_zero]
      ring
    · intro k _ hkj
      apply cubeContribution_eq_zero
      rw [dist_sub_zero]
      exact le_of_not_gt fun hk => hkj (grid_active_unique hc hk hj)
    · simp
  · have hn (j : Fin N) : rho q ≤ dist x (gridCenter hc j) :=
      le_of_not_gt fun hj => h ⟨j, hj⟩
    have hbase : (fun i => cubeViol hc A i x) = fun _ => rho q / 2 :=
      funext fun i => cubeViol_eq_inactive hc A i x hn
    rw [hbase, Finset.sum_eq_zero (fun j _ => cubeContribution_eq_zero F _ (by
      rw [dist_sub_zero]
      exact hn j)), add_zero]

private theorem isCompact_cube : IsCompact (cube d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem integral_cube_expansion (hc : N ≤ q ^ d) (A : Fin N → Labels) (I : Labels)
    (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (hI : ∀ u v : ℕ → ℝ, (∀ i ∈ I, u i = v i) → F u = F v) :
    (∫ x, F (fun i => cubeViol hc A i x) ∂uniformCube d) =
      F (fun _ => rho q / 2) + ∑ j, ∫ y : Point d, cubeContribution q F (A j ∩ I) y := by
  classical
  have hi (j : Fin N) :
      Integrable (fun x => cubeContribution q F (A j ∩ I) (x - gridCenter hc j))
        (uniformCube d) := by
    rw [uniformCube_eq_volume_restrict]
    exact ((continuous_cubeContribution F hF _).comp
      (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact isCompact_cube
  have hconst : Integrable (fun _ : Point d => F (fun _ => rho q / 2)) (uniformCube d) :=
    integrable_const _
  calc
    _ = ∫ x, F (fun _ => rho q / 2) +
        ∑ j, cubeContribution q F (A j ∩ I) (x - gridCenter hc j) ∂uniformCube d :=
      integral_congr_ae (ae_of_all _ fun x => cube_mixture_pointwise hc A I F hI x)
    _ = F (fun _ => rho q / 2) +
        ∑ j, ∫ x, cubeContribution q F (A j ∩ I) (x - gridCenter hc j) ∂uniformCube d := by
      rw [integral_add hconst (integrable_finsetSum _ fun j _ => hi j),
        integral_finsetSum _ (fun j _ => hi j)]
      simp
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [uniformCube_eq_volume_restrict, setIntegral_eq_integral_of_forall_compl_eq_zero,
        integral_sub_right_eq_self]
      intro x hx
      apply cubeContribution_eq_zero
      rw [dist_sub_zero]
      exact le_of_not_gt fun hj => hx (grid_active_mem_cube hc hj)

/-- Equal block counts on the selected labels give equal integrals on the cube. -/
theorem integral_cubeViol_eq_of_marginal (hc : N ≤ q ^ d) (A B : Fin N → Labels) (I : Labels)
    (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (hI : ∀ u v : ℕ → ℝ, (∀ i ∈ I, u i = v i) → F u = F v)
    (hAB : ∀ f : Labels → ℝ, (∑ j, f (A j ∩ I)) = ∑ j, f (B j ∩ I)) :
    (∫ x, F (fun i => cubeViol hc A i x) ∂uniformCube d) =
      ∫ x, F (fun i => cubeViol hc B i x) ∂uniformCube d := by
  rw [integral_cube_expansion hc A I F hF hI, integral_cube_expansion hc B I F hF hI]
  exact congrArg (fun a => F (fun _ => rho q / 2) + a)
    (hAB fun D => ∫ y : Point d, cubeContribution q F D y)

end
end ConstrainedZeta.Hidden
