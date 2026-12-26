import Analysis.ZetaFormula
import Mathlib.MeasureTheory.Integral.Pi

/-! Volume II A §1. Averaging finite mixed derivatives over an arbitrary
probability space of constraints, with repetitions allowed. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open MeasureTheory Finset
noncomputable section

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : Measure A) [IsProbabilityMeasure π]
  (w : A → X → ℝ)

/-- Each tuple is given its own finite family of coordinate slots. -/
def slotWeight {n : ℕ} (s : Fin n → A) (i : ℕ) (x : X) : ℝ :=
  if h : i < n then w (s ⟨i,h⟩) x else 0

def sampledJet {n : ℕ} (s : Fin n → A) : ℝ :=
  observable μ (range n) (slotWeight w s) (List.ofFn (fun i : Fin n => i.val))

def averagedJet (n : ℕ) : ℝ :=
  ∫ s : Fin n → A, sampledJet μ w s ∂Measure.pi (fun _ => π)

theorem sampledJet_eq (hw : Measurable (Function.uncurry w))
    (hb : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (s : Fin n → A) :
    sampledJet μ w s = ∫ x, ∏ i, w (s i) x ∂μ := by
  have hv : Admissible μ (range n) (slotWeight w s) := by
    constructor
    · intro i hi
      have h : Measurable (fun x : X => (s ⟨i,mem_range.mp hi⟩,x)) :=
        measurable_const.prodMk measurable_id
      change Measurable (fun x => slotWeight w s i x)
      simpa only [slotWeight,dif_pos (mem_range.mp hi),Function.comp_def,
        Function.uncurry] using hw.comp h
    · intro i hi
      exact Filter.Eventually.of_forall fun x => by
        simp only [slotWeight,dif_pos (mem_range.mp hi)]
        exact hb _ _
  have hL : ∀ i ∈ List.ofFn (fun i : Fin n => i.val), i ∈ range n := by
    intro i hi
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hi
    exact mem_range.mpr a.isLt
  rw [sampledJet,derivative_formula μ _ _ hv _ hL]
  unfold moment
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,slotWeight,Fin.isLt,dif_pos]

theorem averagedJet_eq (hw : Measurable (Function.uncurry w))
    (hb : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    averagedJet μ π w n = ∫ x, (∫ a, w a x ∂π)^n ∂μ := by
  let P := Measure.pi (fun _ : Fin n => π)
  let f (s : Fin n → A) (x : X) := ∏ i, w (s i) x
  have hm : Measurable (Function.uncurry f) := by
    refine Finset.measurable_fun_prod (f := fun i (z : (Fin n → A) × X) =>
      w (z.1 i) z.2) univ ?_
    intro i _
    have h : Measurable (fun z : (Fin n → A) × X => (z.1 i,z.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hw.comp h
  have hi : Integrable (Function.uncurry f) (P.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun z => ?_
    have h0 : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w (z.1 i) z.2 := fun _ _ => (hb _ _).1
    change ‖∏ i, w (z.1 i) z.2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg h0)]
    exact prod_le_one h0 fun _ _ => (hb _ _).2
  unfold averagedJet
  simp_rw [sampledJet_eq μ w hw hb]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := π) (fun a => w a x))

theorem averaged_moment_conversion (hw : Measurable (Function.uncurry w))
    (hb : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) (c : ℝ) (n : ℕ) :
    (∫ x, (c * (1 - ∫ a, w a x ∂π))^n ∂μ) =
      c^n * ∑ i ∈ range (n+1), (-1:ℝ)^i * n.choose i * averagedJet μ π w i := by
  let f := fun x => ∫ a, w a x ∂π
  have hm : StronglyMeasurable f := hw.stronglyMeasurable.integral_prod_left
  have bound (x : X) : ‖f x‖ ≤ 1 := by
    have hx : Measurable (fun a => w a x) := by
      have h : Measurable (fun a : A => (a,x)) := measurable_id.prodMk measurable_const
      exact hw.comp h
    have hl : ∀ a, ‖w a x‖ ≤ 1 := fun a => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1]
      exact (hb a x).2
    have hi := Integrable.of_bound (μ := π) hx.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hl)
    refine (norm_integral_le_integral_norm _).trans ?_
    exact le_trans (integral_mono hi.norm (integrable_const (1:ℝ)) hl) (by simp)
  have hint (i : ℕ) : Integrable (fun x => (f x)^i) μ := by
    apply Integrable.of_bound (hm.pow i).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      change ‖f x ^ i‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (bound x)
  have hpoly (x : X) : (c * (1 - f x))^n =
      c^n * ∑ i ∈ range (n+1), (-1:ℝ)^i * n.choose i * (f x)^i := by
    rw [mul_pow,sub_eq_neg_add,add_pow]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [one_pow,mul_one,neg_pow]
    ring
  change (∫ x, (c * (1 - f x))^n ∂μ) = _
  simp_rw [hpoly]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,averagedJet_eq μ π w hw hb]

end
end ConstrainedZeta.Hidden
