import Analysis.SlabGeometry
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The slab model on the unit cube with its sup metric and uniform measure. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory
noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ

def cube (d : ℕ) : Set (Point d) :=
  Set.pi Set.univ (fun _ => Set.Icc 0 1)

def uniformCube (d : ℕ) : Measure (Point d) :=
  Measure.pi (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))

local instance unitIntervalProbability :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Icc]

instance (d : ℕ) : IsProbabilityMeasure (uniformCube d) := by
  unfold uniformCube
  infer_instance

/-- The product description gives the ambient Lebesgue measure restricted to the cube. -/
theorem uniformCube_eq_volume_restrict (d : ℕ) :
    uniformCube d = volume.restrict (cube d) := by
  rw [volume_pi]
  exact (Measure.restrict_pi_pi _ _).symm

theorem cube_integral {d : ℕ} (c : Fin d) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x c) ∂uniformCube d) = ∫ y in Set.Icc (0 : ℝ) 1, f y := by
  exact integral_comp_eval (μ := fun _ : Fin d => volume.restrict (Set.Icc (0 : ℝ) 1))
    (i := c) hf.aestronglyMeasurable

theorem cube_eval_mem_Icc {d : ℕ} {x : Point d} (hx : x ∈ cube d) (c : Fin d) :
    x c ∈ Set.Icc (0 : ℝ) 1 :=
  Set.mem_pi.mp hx c (Set.mem_univ _)

private theorem const_mem_cube (d : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (fun _ : Fin d => y) ∈ cube d :=
  Set.mem_pi.mpr fun _ _ => hy

def viol {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ) (x : Point d) : ℝ :=
  slab A i (x c)

theorem viol_lipschitz {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ) :
    LipschitzWith 1 (viol c A i) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa only [viol, Real.dist_eq, NNReal.coe_one, one_mul] using
    (slab_lipschitz A i (x c) (y c)).trans (by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist x y c)

theorem viol_nonneg {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ) (x : Point d) :
    0 ≤ viol c A i x :=
  slab_nonneg A i (x c)

theorem viol_le_rho {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (i : ℕ) (x : Point d) :
    viol c A i x ≤ rho N :=
  slab_le_rho A i (x c)

theorem viol_sum {d N b : ℕ} {U : Labels} (c : Fin d) (A : Fin N → Labels)
    (hu : U.card = 2 * b) (hA : ∀ j, A j ∈ U.powersetCard b) (x : Point d) :
    ∑ i ∈ U, viol c A i x = (U.card : ℝ) * (rho N / 2) :=
  slab_sum A hu hA (x c)

theorem viol_zero_of_disjoint {d N : ℕ} (c : Fin d) (A : Fin N → Labels) {S : Labels}
    (j : Fin N) (hd : Disjoint S (A j)) :
    ∃ x ∈ cube d, ∀ i ∈ S, viol c A i x = 0 := by
  obtain ⟨y, hy, hz⟩ := slab_zero_of_disjoint A j hd
  exact ⟨fun _ => y, const_mem_cube d hy, hz⟩

theorem viol_cover_iff {d N : ℕ} (c : Fin d) (A : Fin N → Labels) (S : Labels) (hN : 0 < N) :
    (∀ j, ¬ Disjoint S (A j)) ↔
      (∀ x ∈ cube d, ∃ i ∈ S, rho N / 2 ≤ viol c A i x) := by
  rw [slab_cover_iff A S hN]
  constructor
  · intro h x hx
    exact h (x c) (cube_eval_mem_Icc hx c)
  · intro h y hy
    exact h (fun _ => y) (const_mem_cube d hy)

theorem viol_excludes_iff {d N : ℕ} (c : Fin d) (A : Fin N → Labels)
    (S : Labels) (hN : 0 < N) :
    (∀ j, ¬ Disjoint S (A j)) ↔ (∀ x ∈ cube d, ∃ i ∈ S, 0 < viol c A i x) := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, hbound⟩ := (viol_cover_iff c A S hN).mp h x hx
    exact ⟨i, hi, (div_pos (rho_pos N) (by norm_num)).trans_le hbound⟩
  · intro h j hd
    obtain ⟨x, hx, hz⟩ := viol_zero_of_disjoint c A j hd
    obtain ⟨i, hi, hp⟩ := h x hx
    rw [hz i hi] at hp
    exact (lt_irrefl 0) hp

end
end ConstrainedZeta.Hidden
