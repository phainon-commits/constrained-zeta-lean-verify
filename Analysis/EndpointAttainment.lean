import Analysis.EndpointCube
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Volume II A §2. The finite-moment gap is attained on the Lipschitz cube class. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
open scoped BoundedContinuousFunction
noncomputable section

private abbrev CubeSpace (d : ℕ) := ↥(cube d)
private abbrev CubeFunction (d : ℕ) := CubeSpace d →ᵇ ℝ

private theorem cubeCompact (d : ℕ) : IsCompact (cube d) := by
  rw [cube, Set.pi_univ_Icc]
  exact isCompact_Icc

private instance cubeSpaceCompact (d : ℕ) : CompactSpace (CubeSpace d) :=
  isCompact_iff_compactSpace.mp (cubeCompact d)

private instance cubeSpaceNonempty (d : ℕ) : Nonempty (CubeSpace d) :=
  (cube_nonempty d).to_subtype

private def cubeMeasure (d : ℕ) : Measure (CubeSpace d) :=
  (volume : Measure (Point d)).comap Subtype.val

private instance cubeMeasureProbability (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  constructor
  have hmap : (cubeMeasure d).map Subtype.val = uniformCube d := by
    rw [cubeMeasure, map_comap_subtype_coe (cubeCompact d).measurableSet,
      uniformCube_eq_volume_restrict]
  change cubeMeasure d (Subtype.val ⁻¹' (univ : Set (Point d))) = 1
  rw [← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, hmap, measure_univ]

private def cubeMoment {d : ℕ} (j : ℕ) (f : CubeFunction d) : ℝ :=
  ∫ x, f x ^ j ∂cubeMeasure d

private theorem continuous_cubeMoment (d j : ℕ) :
    Continuous (cubeMoment (d := d) j) := by
  let integralMap : CubeFunction d → ℝ := fun f => ∫ x, f x ∂cubeMeasure d
  have hi : LipschitzWith 1 integralMap := LipschitzWith.of_dist_le_mul fun f g => by
    change dist (∫ x, f x ∂cubeMeasure d) (∫ x, g x ∂cubeMeasure d) ≤ 1 * dist f g
    rw [dist_eq_norm, dist_eq_norm, one_mul, ← integral_sub
      (f.integrable (cubeMeasure d)) (g.integrable (cubeMeasure d))]
    exact (f - g).norm_integral_le_norm (cubeMeasure d)
  convert hi.continuous.comp (continuous_id.pow j) using 1
  ext f
  simp only [Function.comp_apply, id_eq, integralMap, cubeMoment,
    BoundedContinuousFunction.coe_pow, Pi.pow_apply]

private theorem moment_eq_cubeMoment {d : ℕ} {f : Point d → ℝ} {F : CubeFunction d}
    (h : ∀ x : CubeSpace d, f x = F x) (j : ℕ) :
    moment (uniformCube d) f j = cubeMoment j F := by
  unfold moment cubeMoment
  rw [uniformCube_eq_volume_restrict,
    ← integral_subtype_comap (cubeCompact d).measurableSet]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (fun y : ℝ => y ^ j) (h x))

private def cubeMinimum {d : ℕ} (f : CubeFunction d) : ℝ := sInf (range f)

private theorem cubeMinimum_le {d : ℕ} (f : CubeFunction d) (x : CubeSpace d) :
    cubeMinimum f ≤ f x :=
  csInf_le (isCompact_range f.continuous).bddBelow (mem_range_self x)

private theorem cubeMinimum_attained {d : ℕ} (f : CubeFunction d) :
    ∃ x : CubeSpace d, f x = cubeMinimum f :=
  (isCompact_range f.continuous).sInf_mem (range_nonempty f)

private theorem continuous_cubeMinimum (d : ℕ) : Continuous (cubeMinimum (d := d)) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · obtain ⟨x, hx⟩ := cubeMinimum_attained f
    have hmin := cubeMinimum_le g x
    have habs := abs_le.mp
      (Real.dist_eq _ _ ▸ BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x)
    linarith
  · obtain ⟨x, hx⟩ := cubeMinimum_attained g
    have hmin := cubeMinimum_le f x
    have habs := abs_le.mp
      (Real.dist_eq _ _ ▸ BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x)
    linarith

private theorem minimum_eq_cubeMinimum {d : ℕ} {f : Point d → ℝ} {F : CubeFunction d}
    (h : ∀ x : CubeSpace d, f x = F x) : minimum f = cubeMinimum F := by
  unfold minimum cubeMinimum
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (h ⟨x,hx⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, h x⟩

private def cubeClass (d : ℕ) (L : NNReal) : Set (CubeFunction d) :=
  {f | LipschitzWith L f ∧ ∀ x, f x ∈ Icc 0 1}

private theorem continuous_eval (d : ℕ) (x : CubeSpace d) :
    Continuous (fun f : CubeFunction d => f x) :=
  (BoundedContinuousFunction.evalCLM ℝ x).continuous

private theorem cubeClass_compact (d : ℕ) (L : NNReal) : IsCompact (cubeClass d L) := by
  have hlip : IsClosed {f : CubeFunction d | LipschitzWith L f} := by
    simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval d x).dist (continuous_eval d y)) continuous_const
  have hrange : IsClosed {f : CubeFunction d | ∀ x, f x ∈ Icc 0 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval d x)
  have hc : IsClosed (cubeClass d L) := hlip.inter hrange
  refine BoundedContinuousFunction.arzela_ascoli₂ (Icc 0 1) isCompact_Icc _ hc
    (fun f x hf => hf.2 x) ?_
  refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (L : ℝ) * t) ?_ _
    (fun x y f => f.property.1.dist_le_mul x y)
  have hc' : Continuous (fun t : ℝ => (L : ℝ) * t) := continuous_const.mul continuous_id
  simpa only [ContinuousAt, mul_zero] using hc'.continuousAt (x := (0 : ℝ))

private def restrictCube {d : ℕ} {L : NNReal} {f : Point d → ℝ}
    (h : Admissible L f) : CubeFunction d where
  toFun := fun x => f x
  continuous_toFun := h.lip.continuousOn.domRestrict
  map_bounded' := ⟨1, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := h.unit x x.property
    have hy := h.unit y y.property
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩

private theorem restrictCube_mem {d : ℕ} {L : NNReal} {f : Point d → ℝ}
    (h : Admissible L f) : restrictCube h ∈ cubeClass d L :=
  ⟨LipschitzWith.of_dist_le_mul (fun x y => h.lip.dist_le_mul x x.property y y.property),
    fun x => h.unit x x.property⟩

private def extendCube {d : ℕ} (f : CubeFunction d) (x : Point d) : ℝ := by
  classical
  exact if h : x ∈ cube d then f ⟨x, h⟩ else 0

private theorem extendCube_eq {d : ℕ} (f : CubeFunction d) (x : CubeSpace d) :
    extendCube f x = f x := by
  simp only [extendCube, dif_pos x.property]

private theorem extendCube_admissible {d : ℕ} {L : NNReal} {f : CubeFunction d}
    (h : f ∈ cubeClass d L) : Admissible L (extendCube f) :=
  ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [show extendCube f x = f ⟨x, hx⟩ from extendCube_eq f ⟨x, hx⟩,
      show extendCube f y = f ⟨y, hy⟩ from extendCube_eq f ⟨y, hy⟩]
    exact h.1.dist_le_mul ⟨x,hx⟩ ⟨y,hy⟩,
   fun x hx => extendCube_eq f ⟨x,hx⟩ ▸ h.2 ⟨x,hx⟩⟩

private def cubePairs (d : ℕ) (L : NNReal) (k : ℕ) : Set (CubeFunction d × CubeFunction d) :=
  (cubeClass d L ×ˢ cubeClass d L) ∩
    {p | cubeMinimum p.1 = 0 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → cubeMoment j p.1 = cubeMoment j p.2}

private theorem cubePairs_compact (d : ℕ) (L : NNReal) (k : ℕ) :
    IsCompact (cubePairs d L k) := by
  refine ((cubeClass_compact d L).prod (cubeClass_compact d L)).inter_right ?_
  have hmin : IsClosed {p : CubeFunction d × CubeFunction d | cubeMinimum p.1 = 0} :=
    isClosed_eq ((continuous_cubeMinimum d).comp continuous_fst) continuous_const
  have hm : IsClosed {p : CubeFunction d × CubeFunction d |
      ∀ j : ℕ, 1 ≤ j → j ≤ k → cubeMoment j p.1 = cubeMoment j p.2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_cubeMoment d j).comp continuous_fst)
        ((continuous_cubeMoment d j).comp continuous_snd)
  exact hmin.inter hm

private theorem gaps_eq_image (d : ℕ) (L : NNReal) (k : ℕ) :
    gaps d L k = (fun p : CubeFunction d × CubeFunction d => cubeMinimum p.2) '' cubePairs d L k := by
  ext v
  constructor
  · rintro ⟨f,g,hf,hg,h₀,hj,hv⟩
    have hf' : ∀ x : CubeSpace d, f x = restrictCube hf x := fun _ => rfl
    have hg' : ∀ x : CubeSpace d, g x = restrictCube hg x := fun _ => rfl
    refine ⟨(restrictCube hf, restrictCube hg),
      ⟨⟨restrictCube_mem hf, restrictCube_mem hg⟩, ?_, ?_⟩, ?_⟩
    · exact (minimum_eq_cubeMinimum hf').symm.trans h₀
    · intro j hj₁ hjk
      rw [← moment_eq_cubeMoment hf', ← moment_eq_cubeMoment hg']
      exact hj j hj₁ hjk
    · exact (minimum_eq_cubeMinimum hg').symm.trans hv
  · rintro ⟨⟨F,G⟩,⟨⟨hF,hG⟩,h₀,hj⟩,hv⟩
    refine ⟨extendCube F, extendCube G, extendCube_admissible hF, extendCube_admissible hG,
      (minimum_eq_cubeMinimum (extendCube_eq F)).trans h₀, ?_,
      (minimum_eq_cubeMinimum (extendCube_eq G)).trans hv⟩
    intro j hj₁ hjk
    rw [moment_eq_cubeMoment (extendCube_eq F), moment_eq_cubeMoment (extendCube_eq G)]
    exact hj j hj₁ hjk

/-- Every finite-order matching problem on the cube attains its largest hidden gap. -/
theorem delta_mem_gaps (d : ℕ) (L : NNReal) (k : ℕ) : delta d L k ∈ gaps d L k := by
  have hc : IsCompact (gaps d L k) := by
    rw [gaps_eq_image]
    exact (cubePairs_compact d L k).image ((continuous_cubeMinimum d).comp continuous_snd)
  exact hc.sSup_mem ⟨0, zero_gap d L k⟩

end
end ConstrainedZeta.Hidden.Endpoint

