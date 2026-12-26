import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-! Volume II, A5. Realization of a probability measure by a Lipschitz quantile. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b L : ℝ}

private theorem inv_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun y => μ.real (Iic y)) (𝓝[>] x) (𝓝 (μ.real (Iic x))) := by
  have ht := tendsto_measure_biInter_gt (s := Iic) (μ := μ) (a := x)
    (fun y _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ hy => Iic_subset_Iic.mpr hy)
    ⟨x + 1, by linarith, measure_ne_top _ _⟩
  have he : (⋂ y, ⋂ (_ : y > x), Iic y) = Iic x := by
    ext u
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro h
      by_contra! hu
      obtain ⟨v, hv, hv'⟩ := exists_between hu
      exact hv'.not_ge (h v hv)
    · exact fun h _ hy => h.trans hy.le
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ (Iic x))).comp ht

/-- Increasing quantile, with its lower endpoint explicitly fixed, even at probability zero. -/
def inverseLaw (μ : Measure ℝ) (a u : ℝ) := sInf {x : ℝ | a ≤ x ∧ u ≤ μ.real (Iic x)}

private theorem inv_full (hs : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    μ.real (Iic b) = 1 := by
  have he : Iic b =ᵐ[μ] (univ : Set ℝ) := by
    filter_upwards [hs] with x hx
    exact propext ⟨fun _ => mem_univ x, fun _ => hx.2⟩
  rw [measureReal_congr he]
  simp [measureReal_def]

theorem inv_spec (hab : a ≤ b) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    inverseLaw μ a u ∈ Icc a b ∧ u ≤ μ.real (Iic (inverseLaw μ a u)) := by
  let S := {x : ℝ | a ≤ x ∧ u ≤ μ.real (Iic x)}
  have hb : b ∈ S := ⟨hab, hu.2.trans_eq (inv_full hs).symm⟩
  have ha : ∀ y ∈ S, a ≤ y := fun _ hy => hy.1
  refine ⟨⟨le_csInf ⟨b, hb⟩ ha, csInf_le ⟨a, ha⟩ hb⟩, ?_⟩
  refine ge_of_tendsto (inv_right μ (inverseLaw μ a u)) ?_
  refine eventually_nhdsWithin_of_forall fun y hy => ?_
  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (s := S) ⟨b,hb⟩ (show sInf S < y from hy)
  exact hz.2.trans (measureReal_mono (Iic_subset_Iic.mpr hzy.le))

theorem inv_le_iff (hab : a ≤ b) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    {u x : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hx : a ≤ x) :
    inverseLaw μ a u ≤ x ↔ u ≤ μ.real (Iic x) := by
  constructor
  · intro h
    exact (inv_spec hab hs hu).2.trans (measureReal_mono (Iic_subset_Iic.mpr h))
  · intro h
    unfold inverseLaw
    exact csInf_le ⟨a, fun _ hy => hy.1⟩ ⟨hx, h⟩

private theorem inv_cdf_growth (hm : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
    (y - x)/L ≤ μ.real (Ioo x y)) {x y : ℝ} (hx : a ≤ x) (h : x < y) (hy : y ≤ b) :
    μ.real (Iic x) + (y - x)/L ≤ μ.real (Iic y) := by
  have hd : Disjoint (Iic x) (Ioo x y) :=
    Set.disjoint_left.mpr fun _ hu hv => hv.1.not_ge hu
  calc
    _ ≤ μ.real (Iic x) + μ.real (Ioo x y) := add_le_add_right (hm x y hx h hy) _
    _ = μ.real (Iio y) := by rw [← measureReal_union hd measurableSet_Ioo, Iic_union_Ioo_eq_Iio h]
    _ ≤ _ := measureReal_mono Iio_subset_Iic_self

theorem inverseLaw_mono (hab : a ≤ b) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    MonotoneOn (inverseLaw μ a) (Icc 0 1) := by
  intro u hu v hv h
  obtain ⟨hx, hv'⟩ := inv_spec hab hs hv
  exact (inv_le_iff hab hs hu hx.1).mpr (h.trans hv')

theorem inverseLaw_lip (hab : a ≤ b) (hL : 0 < L) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hm : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (y - x)/L ≤ μ.real (Ioo x y)) :
    LipschitzOnWith (NNReal.mk L hL.le) (inverseLaw μ a) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  change _ ≤ L * _
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, dist_comm u v]
    exact this v hv u hu (le_of_not_ge huv)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (inverseLaw_mono hab hs hu hv huv)),
     abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
  rcases huv.eq_or_lt with rfl | h
  · simp
  let y := inverseLaw μ a u + L * (v - u)
  obtain ⟨hx, hu'⟩ := inv_spec hab hs hu
  have hxy : inverseLaw μ a u < y := lt_add_of_pos_right _ (mul_pos hL (sub_pos.mpr h))
  have hle : inverseLaw μ a v ≤ y := by
    by_cases hy : y ≤ b
    · have hg := inv_cdf_growth hm hx.1 hxy hy
      have he : (y - inverseLaw μ a u)/L = v - u := by
        rw [show y - inverseLaw μ a u = L * (v - u) by unfold y; ring, mul_div_cancel_left₀ _ hL.ne']
      apply (inv_le_iff hab hs hv (hx.1.trans hxy.le)).mpr
      linarith
    · exact (inv_spec hab hs hv).1.2.trans (le_of_not_ge hy)
  unfold y at hle
  linarith

theorem inverseLaw_image (hab : a ≤ b) (hL : 0 < L) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hm : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (y - x)/L ≤ μ.real (Ioo x y)) :
    inverseLaw μ a '' Icc 0 1 = Icc a b := by
  have hz := inv_spec hab hs (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  have ho := inv_spec hab hs (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  have h0 : inverseLaw μ a 0 = a := le_antisymm
    ((inv_le_iff hab hs (left_mem_Icc.mpr zero_le_one) le_rfl).mpr measureReal_nonneg) hz.1.1
  have h1 : inverseLaw μ a 1 = b := by
    apply le_antisymm ho.1.2
    by_contra! he
    have hg := inv_cdf_growth hm ho.1.1 he le_rfl
    have hp := div_pos (sub_pos.mpr he) hL
    linarith [ho.2, inv_full hs]
  refine Subset.antisymm (MapsTo.image_subset (fun _ hu => (inv_spec hab hs hu).1)) ?_
  have hi := intermediate_value_Icc (show (0:ℝ) ≤ 1 from zero_le_one)
    (inverseLaw_lip hab hL hs hm).continuousOn
  rwa [h0, h1] at hi

theorem inverseLaw_map (hab : a ≤ b) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hf : ContinuousOn (inverseLaw μ a) (Icc 0 1)) :
    (volume.restrict (Icc 0 1)).map (inverseLaw μ a) = μ := by
  have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply_of_aemeasurable (hf.aemeasurable measurableSet_Icc) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Icc]
  by_cases hax : a ≤ x
  · have he : inverseLaw μ a ⁻¹' Iic x ∩ Icc (0:ℝ) 1 = Icc 0 (μ.real (Iic x)) := by
      ext u
      constructor
      · intro h
        exact ⟨h.2.1, (inv_le_iff hab hs h.2 hax).mp h.1⟩
      · intro h
        have hu : u ∈ Icc (0:ℝ) 1 := ⟨h.1, h.2.trans measureReal_le_one⟩
        exact ⟨(inv_le_iff hab hs hu hax).mpr h.2, hu⟩
    rw [he, Real.volume_Icc, sub_zero, ofReal_measureReal]
  · have he : inverseLaw μ a ⁻¹' Iic x ∩ Icc (0:ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hax ((inv_spec hab hs hu.2).1.1.trans hu.1)
    have hμ : Iic x =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [hs] with u hu
      exact propext ⟨fun h => False.elim (hax (hu.1.trans h)), fun h => False.elim h⟩
    rw [he, measure_congr hμ, measure_empty, measure_empty]

/-- It suffices to assume the baseline estimate on open subintervals. -/
theorem exists_inverse_law (hab : a ≤ b) (hL : 0 < L) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hm : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (y - x)/L ≤ μ.real (Ioo x y)) :
    ∃ f : ℝ → ℝ, LipschitzOnWith (NNReal.mk L hL.le) f (Icc 0 1) ∧
      f '' Icc 0 1 = Icc a b ∧ (volume.restrict (Icc 0 1)).map f = μ := by
  have hf := inverseLaw_lip hab hL hs hm
  exact ⟨_, hf, inverseLaw_image hab hL hs hm, inverseLaw_map hab hs hf.continuousOn⟩

/-- A5 realization. Atoms are allowed, including at both endpoints. -/
theorem exists_inverse_of_dominates (hab : a ≤ b) (hL : 0 < L)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hm : ENNReal.ofReal (1/L) • volume.restrict (Icc a b) ≤ μ) :
    ∃ f : ℝ → ℝ, LipschitzOnWith (NNReal.mk L hL.le) f (Icc 0 1) ∧
      f '' Icc 0 1 = Icc a b ∧ (volume.restrict (Icc 0 1)).map f = μ := by
  apply exists_inverse_law hab hL hs
  intro x y hx h hy
  have hi : Ioo x y ⊆ Icc a b :=
    fun _ hu => ⟨hx.trans hu.1.le, hu.2.le.trans hy⟩
  have ht : (ENNReal.ofReal (1/L) • volume.restrict (Icc a b)).real (Ioo x y) ≤ μ.real (Ioo x y) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp hm _ measurableSet_Ioo)
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr hi, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr h.le)] at ht
  rw [one_div, mul_comm, ← div_eq_mul_inv] at ht
  exact ht

end
end ConstrainedZeta.Hidden.Endpoint

