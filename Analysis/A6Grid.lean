import Analysis.A6Lattice
import Analysis.A6Product
import Analysis.A6Hat
import Analysis.A6Bridge

/-! The grid construction attaining the finite certificate exponent. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section
variable {n d : ℕ}

def gridHat (i : Nodes n d) (x : UnitCube d) :=
  (1/(n:ℝ)) * ∏ k, hat n (i k) (x.val k)

theorem gridHat_lip (hn : 0 < n) (i : Nodes n d) :
    LipschitzWith (d:NNReal) (gridHat i) :=
  scaled_product_lip (hat n) hn (hat_unit n) (hat_lip n) i

theorem gridHat_bound (i : Nodes n d) (x : UnitCube d) :
    gridHat i x ∈ Set.Icc (0:ℝ) (1/n) := by
  have h (k : Fin d) := hat_unit n (i k) (x.val k)
  have h₁ := prod_le_one (s := Finset.univ) (fun k _ => (h k).1) (fun k _ => (h k).2)
  exact ⟨mul_nonneg (by positivity) (prod_nonneg fun k _ => (h k).1),
    mul_le_of_le_one_right (by positivity) h₁⟩

theorem gridHat_sum (hn : 0 < n) (x : UnitCube d) :
    ∑ i : Nodes n d, gridHat i x = 1/(n:ℝ) := by
  unfold gridHat
  rw [← Finset.mul_sum, product_sum (hat n) (fun _ h => hat_partition hn h) x, mul_one]

theorem gridHat_mean (hn : 0 < n) (x : UnitCube d) :
    averageViolation (gridLaw n d) gridHat x = 1/((n:ℝ)*(n+1:ℝ)^d) := by
  rw [averageViolation, gridLaw_integral, gridHat_sum hn]
  ring

theorem gridHat_vertex (hn : 0 < n) (i j : Nodes n d) :
    gridHat i (vertex hn j) = if i = j then 1/(n:ℝ) else 0 := by
  change 1/(n:ℝ) * (∏ k, hat n (i k) ((j k).val / (n:ℝ))) = _
  simp_rw [hat_vertex hn]
  by_cases hij : i = j
  · subst j
    simp
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
  rw [if_neg hij, Finset.prod_eq_zero (mem_univ k) (if_neg hk), mul_zero]

theorem gridHat_optimal (hn : 0 < n) (π : Measure (Nodes n d)) [IsProbabilityMeasure π] :
    ∃ x, averageViolation π gridHat x ≤ 1/((n:ℝ)*(n+1:ℝ)^d) := by
  obtain ⟨j,hj⟩ := vertex_mean_bound hn π (gridHat_vertex hn)
  exact ⟨vertex hn j,hj⟩

theorem gridHat_variance (hn : 0 < n) (μ : Measure (UnitCube d)) [IsProbabilityMeasure μ] :
    variance μ (averageViolation (gridLaw n d) gridHat) = 0 := by
  simp [variance,moment,gridHat_mean hn]

/-- All labels are needed, including at half the uniform margin. -/
theorem gridHat_exact (hn : 0 < n) {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : τ < 1/((n:ℝ)*(n+1:ℝ)^d)) (S : Finset (Nodes n d)) :
    (∀ x, ∃ i ∈ S, τ < gridHat i x) ↔ S.card = (n+1)^d := by
  rw [← nodes_card, Finset.card_eq_iff_eq_univ]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨i,hi,hj⟩ := h (vertex hn j)
    rw [gridHat_vertex hn] at hj
    by_cases he : i = j
    · exact he ▸ hi
    · rw [if_neg he] at hj
      exact (hτ.not_gt hj).elim
  · rintro rfl x
    by_contra! hab
    have hm : averageViolation (gridLaw n d) gridHat x ≤ τ := by
      unfold averageViolation
      simpa using integral_mono (μ := gridLaw n d)
        (f := fun i => gridHat i x) Integrable.of_finite (integrable_const τ)
        (fun i => hab i (mem_univ i))
    rw [gridHat_mean hn] at hm
    exact ht.not_ge hm

end
end ConstrainedZeta.Hidden.Endpoint
