import Analysis.ZetaSlots
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! Uniform finite slot measures and the discrete hard-passage indicators. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open MeasureTheory
open scoped ENNReal

noncomputable section

def slotMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (slotMeasure N) where
  measure_univ := by
    rw [slotMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne N) (by simp)

theorem slotMeasure_integral {N : ℕ} (f : Fin N → ℝ) :
    (∫ j, f j ∂slotMeasure N) = (N : ℝ)⁻¹ * ∑ j, f j := by
  simp only [slotMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

def slotResidual {N : ℕ} (A : Fin N → Labels) (i : ℕ) (j : Fin N) : ℝ :=
  if i ∈ A j then 1 else 0

theorem slotResidual_measurable {N : ℕ} (A : Fin N → Labels) (i : ℕ) :
    Measurable (slotResidual A i) :=
  measurable_of_countable _

theorem slotResidual_nonneg {N : ℕ} (A : Fin N → Labels) (i : ℕ) (j : Fin N) :
    0 ≤ slotResidual A i j := by
  unfold slotResidual
  split <;> norm_num

def w {N : ℕ} (A : Fin N → Labels) (i : ℕ) (j : Fin N) : ℝ :=
  if i ∈ A j then 0 else 1

theorem w_measurable {N : ℕ} (A : Fin N → Labels) (i : ℕ) : Measurable (w A i) :=
  measurable_of_countable _

theorem w_mem_Icc {N : ℕ} (A : Fin N → Labels) (i : ℕ) (j : Fin N) :
    w A i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold w
  split <;> simp

theorem w_eq_hard_indicator {N : ℕ} (A : Fin N → Labels) (i : ℕ) (j : Fin N) :
    w A i j = if slotResidual A i j = 0 then 1 else 0 := by
  by_cases hi : i ∈ A j <;> simp [w, slotResidual, hi]

theorem w_prod_eq {N : ℕ} (A : Fin N → Labels) (L : List ℕ) (j : Fin N) :
    (L.map (fun i => w A i j)).prod = if Disjoint L.toFinset (A j) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hi : i ∈ A j <;> simp [w, hi, Finset.disjoint_insert_left]

theorem Slots.integral_w_prod {N b : ℕ} {U : Labels} {p : Law} {A : Fin N → Labels}
    (a : Slots (U.powersetCard b) p A) (L : List ℕ) :
    (∫ j, (L.map (fun i => w A i j)).prod ∂slotMeasure N) = hard U b p L := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast a.size.ne'
  rw [slotMeasure_integral]
  simp_rw [w_prod_eq]
  rw [a.hard_sum, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end
end ConstrainedZeta.Hidden
