import Analysis.A7Cube

/-! The finite label law and optimality by averaging over all grid vertices. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
abbrev Nodes (n d : ℕ) := Fin d → Fin (n+1)
variable {n d : ℕ}

theorem nodes_card (n d : ℕ) : Fintype.card (Nodes n d) = (n+1)^d := by
  simp [Nodes]

def gridLaw (n d : ℕ) : Measure (Nodes n d) :=
  (Fintype.card (Nodes n d) : ℝ≥0∞)⁻¹ • Measure.count

instance (n d : ℕ) : IsProbabilityMeasure (gridLaw n d) where
  measure_univ := by
    rw [gridLaw, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem gridLaw_integral (f : Nodes n d → ℝ) :
    (∫ j, f j ∂gridLaw n d) = ((n+1:ℝ)^d)⁻¹ * ∑ j, f j := by
  simp only [gridLaw, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [nodes_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

def vertex (hn : 0 < n) (i : Nodes n d) : UnitCube d :=
  ⟨fun k => (i k).val / (n:ℝ), by
    apply Set.mem_pi.mpr
    intro k _
    exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < n)).mpr
      (by exact_mod_cast Nat.le_of_lt_succ (i k).isLt)⟩⟩

theorem vertex_mean_bound (hn : 0 < n) (π : Measure (Nodes n d)) [IsProbabilityMeasure π]
    {g : Nodes n d → UnitCube d → ℝ}
    (hv : ∀ i j, g i (vertex hn j) = if i=j then 1/(n:ℝ) else 0) :
    ∃ j : Nodes n d, (∫ i, g i (vertex hn j) ∂π) ≤ 1/((n:ℝ)*(n+1:ℝ)^d) := by
  classical
  have hsum : ∑ j, ∫ i, g i (vertex hn j) ∂π = 1 / (n:ℝ) := by
    rw [← integral_finsetSum _ (fun j _ => Integrable.of_finite)]
    simp [hv]
  by_contra! ha
  have hlt := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun j _ => ha j)
  rw [hsum,sum_const,card_univ,nodes_card,nsmul_eq_mul] at hlt
  push_cast at hlt
  have he : (n+1:ℝ)^d * (1/((n:ℝ)*(n+1:ℝ)^d)) = 1/(n:ℝ) := by
    field_simp
  exact (not_lt.mpr he.ge) hlt

end
end ConstrainedZeta.Hidden.Endpoint
