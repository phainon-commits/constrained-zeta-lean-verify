import Analysis.SlabGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! The first-coordinate integrals of the slab construction, including the
full selected marginal and its hard pass probability. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory
open scoped BigOperators
noncomputable section

private def slabLocal (N : ℕ) (D : Labels) (y : ℝ) (i : ℕ) : ℝ :=
  rho N / 2 * (1 + (if i ∈ D then (1 : ℝ) else -1) * bump (rho N) y)

private def slabContribution (N : ℕ) (F : (ℕ → ℝ) → ℝ) (D : Labels) (y : ℝ) : ℝ :=
  F (slabLocal N D y) - F (fun _ => rho N / 2)

private theorem slabContribution_eq_zero {N : ℕ} (F : (ℕ → ℝ) → ℝ)
    (D : Labels) {y : ℝ} (hy : rho N ≤ |y|) :
    slabContribution N F D y = 0 := by
  have h : slabLocal N D y = fun _ => rho N / 2 := by
    funext i
    simp [slabLocal, bump_eq_zero_of_le (rho_pos N) hy]
  simp [slabContribution, h]

private theorem continuous_slabContribution (N : ℕ) (F : (ℕ → ℝ) → ℝ)
    (hF : Continuous F) (D : Labels) : Continuous (slabContribution N F D) := by
  refine (hF.comp (continuous_pi fun i => ?_)).sub continuous_const
  unfold slabLocal bump
  fun_prop

private theorem slab_active_mem_unit {N : ℕ} {j : Fin N} {x : ℝ}
    (hx : |x - center j| < rho N) : x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_lt.mp hx
  have h0 := center_sub_rho_nonneg j
  have h1 := center_add_rho_le_one j
  exact ⟨by linarith, by linarith⟩

private theorem slab_mixture_pointwise {N : ℕ} (A : Fin N → Labels) (I : Labels)
    (F : (ℕ → ℝ) → ℝ)
    (hI : ∀ u v : ℕ → ℝ, (∀ i ∈ I, u i = v i) → F u = F v) (x : ℝ) :
    F (fun i => slab A i x) =
      F (fun _ => rho N / 2) + ∑ j, slabContribution N F (A j ∩ I) (x - center j) := by
  classical
  by_cases h : ∃ j : Fin N, |x - center j| < rho N
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · have hlocal : F (fun i => slab A i x) = F (slabLocal N (A j ∩ I) (x - center j)) := by
        apply hI
        intro i hi
        rw [slab_eq_active A i x j hj]
        simp [slabLocal, hi]
      rw [hlocal]
      unfold slabContribution
      ring
    · intro k _ hkj
      apply slabContribution_eq_zero
      exact le_of_not_gt fun hk => hkj (active_index_unique hk hj)
    · simp
  · have hn (j : Fin N) : rho N ≤ |x - center j| :=
      le_of_not_gt fun hj => h ⟨j, hj⟩
    have hbase : (fun i => slab A i x) = fun _ => rho N / 2 :=
      funext fun i => slab_eq_inactive A i x hn
    rw [hbase, Finset.sum_eq_zero (fun j _ => slabContribution_eq_zero F _ (hn j)), add_zero]

private theorem integral_slab_expansion {N : ℕ} (A : Fin N → Labels) (I : Labels)
    (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (hI : ∀ u v : ℕ → ℝ, (∀ i ∈ I, u i = v i) → F u = F v) :
    (∫ x in Set.Icc (0 : ℝ) 1, F (fun i => slab A i x)) =
      F (fun _ => rho N / 2) + ∑ j, ∫ y, slabContribution N F (A j ∩ I) y := by
  classical
  have hcont (j : Fin N) :
      Continuous (fun x => slabContribution N F (A j ∩ I) (x - center j)) :=
    (continuous_slabContribution N F hF _).comp (continuous_id.sub continuous_const)
  have hi (j : Fin N) :
      IntegrableOn (fun x => slabContribution N F (A j ∩ I) (x - center j))
        (Set.Icc (0 : ℝ) 1) :=
    (hcont j).integrableOn_Icc
  have hconst : IntegrableOn (fun _ : ℝ => F (fun _ => rho N / 2)) (Set.Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  calc
    _ = ∫ x in Set.Icc (0 : ℝ) 1, F (fun _ => rho N / 2) +
        ∑ j, slabContribution N F (A j ∩ I) (x - center j) :=
      setIntegral_congr_fun measurableSet_Icc (fun x _ => slab_mixture_pointwise A I F hI x)
    _ = F (fun _ => rho N / 2) +
        ∑ j, ∫ x in Set.Icc (0 : ℝ) 1, slabContribution N F (A j ∩ I) (x - center j) := by
      rw [integral_add hconst (by
        exact integrable_finsetSum _ fun j _ => hi j)]
      rw [integral_finsetSum _ (fun j _ => hi j), setIntegral_const]
      simp [Real.volume_real_Icc_of_le zero_le_one]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        integral_sub_right_eq_self]
      exact fun x hx => slabContribution_eq_zero F _
        (le_of_not_gt fun hj => hx (slab_active_mem_unit hj))

/-- Equal restricted block counts preserve every continuous selected-coordinate integral. -/
theorem integral_slab_eq_of_marginal {N : ℕ} (A B : Fin N → Labels) (I : Labels)
    (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (hI : ∀ u v : ℕ → ℝ, (∀ i ∈ I, u i = v i) → F u = F v)
    (hAB : ∀ f : Labels → ℝ, (∑ j, f (A j ∩ I)) = ∑ j, f (B j ∩ I)) :
    (∫ x in Set.Icc (0 : ℝ) 1, F (fun i => slab A i x)) =
      ∫ x in Set.Icc (0 : ℝ) 1, F (fun i => slab B i x) := by
  rw [integral_slab_expansion A I F hF hI, integral_slab_expansion B I F hF hI]
  exact congrArg (fun a => F (fun _ => rho N / 2) + a)
    (hAB fun D => ∫ y, slabContribution N F D y)

private def slabPlatform {N : ℕ} (j : Fin N) : Set ℝ :=
  Set.Icc (center j - rho N / 2) (center j + rho N / 2)

private theorem mem_slabPlatform {N : ℕ} {j : Fin N} {x : ℝ} :
    x ∈ slabPlatform j ↔ |x - center j| ≤ rho N / 2 := by
  rw [abs_le]
  constructor
  · intro hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem slabPlatform_active {N : ℕ} {j : Fin N} {x : ℝ}
    (hx : x ∈ slabPlatform j) : |x - center j| < rho N := by
  have h := mem_slabPlatform.mp hx
  linarith [rho_pos N]

private theorem slab_hard_iff {N : ℕ} (A : Fin N → Labels) (I : Labels) (hI : I.Nonempty)
    (x : ℝ) : (∀ i ∈ I, slab A i x = 0) ↔
      ∃ j, Disjoint I (A j) ∧ x ∈ slabPlatform j := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := hI
    by_cases h : ∃ j : Fin N, |x - center j| < rho N
    · obtain ⟨j, hj⟩ := h
      have hd : Disjoint I (A j) := by
        rw [Finset.disjoint_left]
        intro k hk hA
        have hzk := hz k hk
        rw [slab_eq_active A k x j hj, if_pos hA, one_mul] at hzk
        have hp : 0 < rho N / 2 := by linarith [rho_pos N]
        exact (ne_of_gt (mul_pos hp (by linarith [bump_nonneg (rho N) (x - center j)]))) hzk
      refine ⟨j, hd, mem_slabPlatform.mpr ((bump_eq_one_iff (rho_pos N)).mp ?_)⟩
      have hzi := hz i hi
      rw [slab_eq_active A i x j hj, if_neg (Finset.disjoint_left.mp hd hi)] at hzi
      have hρ : rho N / 2 ≠ 0 := ne_of_gt (by linarith [rho_pos N])
      rcases mul_eq_zero.mp hzi with he | he
      · exact (hρ he).elim
      · linarith
    · have hn (j : Fin N) : rho N ≤ |x - center j| :=
        le_of_not_gt fun hj => h ⟨j, hj⟩
      have hzi := hz i hi
      rw [slab_eq_inactive A i x hn] at hzi
      linarith [rho_pos N]
  · rintro ⟨j, hd, hx⟩ i hi
    rw [slab_eq_active A i x j (slabPlatform_active hx),
      if_neg (Finset.disjoint_left.mp hd hi),
      (bump_eq_one_iff (rho_pos N)).mpr (mem_slabPlatform.mp hx)]
    ring

private def slabPlatformTerm {N : ℕ} (A : Fin N → Labels) (I : Labels)
    (j : Fin N) (x : ℝ) : ℝ :=
  if Disjoint I (A j) then (slabPlatform j).indicator (fun _ => 1) x else 0

private theorem slab_hard_pointwise {N : ℕ} (A : Fin N → Labels) (I : Labels)
    (hI : I.Nonempty) (x : ℝ) :
    {x : ℝ | ∀ i ∈ I, slab A i x = 0}.indicator (fun _ => (1 : ℝ)) x =
      ∑ j, slabPlatformTerm A I j x := by
  classical
  by_cases h : ∃ j, Disjoint I (A j) ∧ x ∈ slabPlatform j
  · obtain ⟨j, hd, hx⟩ := h
    have hp : x ∈ {x : ℝ | ∀ i ∈ I, slab A i x = 0} :=
      (slab_hard_iff A I hI x).mpr ⟨j, hd, hx⟩
    rw [Set.indicator_of_mem hp]
    rw [Finset.sum_eq_single j]
    · simp [slabPlatformTerm, hd, Set.indicator_of_mem hx]
    · intro k _ hkj
      have hnot : x ∉ slabPlatform k := fun hk =>
        hkj (active_index_unique (slabPlatform_active hk) (slabPlatform_active hx))
      simp [slabPlatformTerm, Set.indicator_of_notMem hnot]
    · simp
  · have hp : x ∉ {x : ℝ | ∀ i ∈ I, slab A i x = 0} :=
      fun hx => h ((slab_hard_iff A I hI x).mp hx)
    rw [Set.indicator_of_notMem hp]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases hd : Disjoint I (A j)
    · have hnot : x ∉ slabPlatform j := fun hx => h ⟨j, hd, hx⟩
      simp [slabPlatformTerm, hd, Set.indicator_of_notMem hnot]
    · simp [slabPlatformTerm, hd]

/-- For a nonempty set of labels the hard pass probability is the length
of one platform times the number of blocks disjoint from the labels. -/
theorem integral_slab_hard {N : ℕ} (A : Fin N → Labels) (I : Labels) (hI : I.Nonempty) :
    (∫ x in Set.Icc (0 : ℝ) 1, {x : ℝ | ∀ i ∈ I, slab A i x = 0}.indicator
      (fun _ => (1 : ℝ)) x) =
      rho N * ∑ j, if Disjoint I (A j) then (1 : ℝ) else 0 := by
  classical
  have hmeas (j : Fin N) : MeasurableSet (slabPlatform j) := measurableSet_Icc
  have hi (j : Fin N) : Integrable (fun x => slabPlatformTerm A I j x) := by
    by_cases hd : Disjoint I (A j)
    · simp only [slabPlatformTerm, hd, if_true]
      exact (integrable_indicator_iff (hmeas j)).mpr (by
        unfold slabPlatform
        exact integrableOn_const isCompact_Icc.measure_ne_top)
    · simp [slabPlatformTerm, hd]
  rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => slab_hard_pointwise A I hI x),
    integral_finsetSum _ (fun j _ => (hi j).integrableOn), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · by_cases hd : Disjoint I (A j)
    · simp only [slabPlatformTerm, hd, if_true, mul_one]
      rw [integral_indicator (hmeas j), setIntegral_const, smul_eq_mul, mul_one]
      unfold slabPlatform
      rw [Real.volume_real_Icc_of_le (by linarith [rho_pos N])]
      ring
    · simp [slabPlatformTerm, hd]
  · intro x hx
    have hnot : x ∉ slabPlatform j := fun h =>
      hx (slab_active_mem_unit (slabPlatform_active h))
    simp [slabPlatformTerm, Set.indicator_of_notMem hnot]

end
end ConstrainedZeta.Hidden




