import Analysis.EndpointCube

/-! The uniform law on the cube subtype and its metric ball volumes. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory Filter
open scoped Topology

noncomputable section

abbrev UnitCube (d : ℕ) := ↥(cube d)

def cubeLaw (d : ℕ) : Measure (UnitCube d) :=
  (volume : Measure (Point d)).comap Subtype.val

private theorem a7_cube_measurable (d : ℕ) : MeasurableSet (cube d) := by
  rw [cube, Set.pi_univ_Icc]
  exact measurableSet_Icc

private theorem a7_cubeLaw_map (d : ℕ) : (cubeLaw d).map Subtype.val = uniformCube d := by
  rw [cubeLaw, map_comap_subtype_coe (a7_cube_measurable d), uniformCube_eq_volume_restrict]

instance cubeLawProbability (d : ℕ) : IsProbabilityMeasure (cubeLaw d) := by
  constructor
  change cubeLaw d (Subtype.val ⁻¹' (Set.univ : Set (Point d))) = 1
  rw [← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, a7_cubeLaw_map, measure_univ]

private theorem a7_cubeLaw_preimage {d : ℕ} {s : Set (Point d)} (hs : MeasurableSet s) :
    (cubeLaw d).real (Subtype.val ⁻¹' s) = (uniformCube d).real s := by
  simp only [Measure.real, ← Measure.map_apply measurable_subtype_coe hs, a7_cubeLaw_map]

def origin (d : ℕ) : UnitCube d :=
  ⟨0, Set.mem_pi.mpr fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

def corner (d : ℕ) : UnitCube d :=
  ⟨fun _ => 1, Set.mem_pi.mpr fun _ _ => ⟨zero_le_one, le_rfl⟩⟩

/-- An open sup-metric ball in the unit cube has measure at least its radius to the dimension. -/
theorem cube_ball {d : ℕ} (x : UnitCube d) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    r ^ d ≤ (cubeLaw d).real (Metric.ball x r) := by
  change r ^ d ≤ (cubeLaw d).real (Subtype.val ⁻¹' Metric.ball (x : Point d) r)
  rw [a7_cubeLaw_preimage measurableSet_ball]
  have hlip : LipschitzOnWith 1 (fun y : Point d => dist y (x : Point d)) (cube d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y _ z _
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_dist_sub_le y z (x : Point d)
  have hbound (t : ℝ) (ht : 0 ≤ t) (htr : t < r) :
      t ^ d ≤ (uniformCube d).real (Metric.ball (x : Point d) r) := by
    have htail := lower_tail (by norm_num : (0 : NNReal) < 1) hlip x.property (dist_self _)
      ht (by simpa using htr.le.trans hr₁)
    rw [NNReal.coe_one, div_one] at htail
    refine htail.trans (measureReal_mono ?_)
    intro y hy
    exact (show dist y (x : Point d) ≤ t from hy).trans_lt htr
  have : (𝓝[Set.Iio r] r).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hcont : Tendsto (fun t : ℝ => t ^ d) (𝓝[Set.Iio r] r) (𝓝 (r ^ d)) :=
    (continuous_id.pow d).continuousAt.continuousWithinAt
  apply le_of_tendsto hcont
  have hleft : Set.Iio r ∈ 𝓝[Set.Iio r] r := self_mem_nhdsWithin
  have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Iio r] r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)
  filter_upwards [hleft, hpos] with t ht₁ ht₀
  exact hbound t (show 0 < t from ht₀).le ht₁

/-- The distance to the origin has distribution function `r^d` on the unit interval. -/
theorem origin_cdf {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (cubeLaw d).real {y | dist y (origin d) ≤ r} = r ^ d := by
  let b : Point d := fun _ => r
  have heq : {y : UnitCube d | dist y (origin d) ≤ r} =
      Subtype.val ⁻¹' Set.Icc (0 : Point d) b := by
    ext y
    change dist (y : Point d) (0 : Point d) ≤ r ↔ (y : Point d) ∈ Set.Icc 0 b
    rw [dist_pi_le_iff hr]
    have hy₀ (i : Fin d) : 0 ≤ (y : Point d) i := (cube_eval_mem_Icc y.property i).1
    have hdist (i : Fin d) : dist ((y : Point d) i) 0 = (y : Point d) i := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy₀ i)]
    constructor
    · intro hy
      refine ⟨hy₀, fun i => ?_⟩
      exact (hdist i) ▸ hy i
    · intro hy i
      exact (hdist i).symm ▸ hy.2 i
  have hbox : Set.Icc (0 : Point d) b ⊆ cube d := by
    intro y hy
    exact Set.mem_pi.mpr fun i _ => ⟨hy.1 i, (hy.2 i).trans hr₁⟩
  have hb : (0 : Point d) ≤ b := fun _ => hr
  rw [heq, a7_cubeLaw_preimage measurableSet_Icc, Measure.real, uniformCube_eq_volume_restrict,
    Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hbox,
    Real.volume_Icc_pi_toReal hb]
  simp [b]

/-- In positive dimension the all-ones corner is at distance one from the origin. -/
theorem dist_corner {d : ℕ} (hd : 0 < d) : dist (corner d) (origin d) = 1 := by
  change dist (fun _ : Fin d => (1 : ℝ)) (0 : Point d) = 1
  apply le_antisymm
  · apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    change dist (1 : ℝ) 0 ≤ 1
    norm_num [Real.dist_eq]
  · let i : Fin d := ⟨0, hd⟩
    calc
      1 = dist ((fun _ : Fin d => (1 : ℝ)) i) ((0 : Point d) i) := by norm_num [Real.dist_eq]
      _ ≤ _ := dist_le_pi_dist (fun _ : Fin d => (1 : ℝ)) (0 : Point d) i

end

end ConstrainedZeta.Hidden.Endpoint
