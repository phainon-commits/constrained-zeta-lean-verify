import Analysis.A7Cube
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Volume II A §2.4. The radial coordinate at the upper corner and the
distribution of the cone removed at the origin. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

variable {d : ℕ} {r : ℝ} {x : Point d}

def cornerRadius (x : Point d) : ℝ := ‖1 - x‖

theorem cornerRadius_dist (x : Point d) : cornerRadius x = dist x 1 := by
  rw [dist_comm, dist_eq_norm, cornerRadius]

theorem cornerRadius_lip (d : ℕ) : LipschitzWith 1 (@cornerRadius d) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, cornerRadius_dist, cornerRadius_dist, NNReal.coe_one, one_mul]
  exact abs_dist_sub_le x y 1

theorem cornerRadius_zero (hd : 0 < d) : cornerRadius (0 : Point d) = 1 := by
  rw [cornerRadius_dist, dist_comm]
  exact dist_corner hd

theorem cornerRadius_one (d : ℕ) : cornerRadius (1 : Point d) = 0 := by
  rw [cornerRadius_dist, dist_self]

theorem cornerRadius_le_iff (hx : x ∈ cube d) (hr : 0 ≤ r) :
    cornerRadius x ≤ r ↔ ∀ i, 1-r ≤ x i := by
  rw [cornerRadius_dist, dist_comm, dist_pi_le_iff hr]
  apply forall_congr'
  intro i
  change dist (1:ℝ) (x i) ≤ r ↔ _
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (cube_eval_mem_Icc hx i).2)]
  exact sub_le_comm

theorem cornerRadius_mem (hx : x ∈ cube d) : cornerRadius x ∈ Icc (0:ℝ) 1 := by
  refine ⟨norm_nonneg _, (cornerRadius_le_iff hx zero_le_one).mpr ?_⟩
  intro i
  rw [sub_self]
  exact (cube_eval_mem_Icc hx i).1

theorem cornerRadius_prob_mem (hx : x ∈ cube d) :
    1 - (cornerRadius x)^d ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := cornerRadius_mem hx
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h₀ h₁), sub_le_self _ (pow_nonneg h₀ _)⟩

theorem cornerRadius_cdf (d : ℕ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (uniformCube d).real {x | cornerRadius x ≤ r} = r^d := by
  let a : Point d := fun _ => 1-r
  have he : {x : Point d | cornerRadius x ≤ r} ∩ cube d = Icc a 1 := by
    ext y
    constructor
    · rintro ⟨hy,hc⟩
      exact ⟨(cornerRadius_le_iff hc hr).mp hy, fun i => (cube_eval_mem_Icc hc i).2⟩
    · intro hy
      have hc : y ∈ cube d := mem_pi.mpr fun i _ =>
        ⟨(sub_nonneg.mpr hr₁).trans (hy.1 i), hy.2 i⟩
      exact ⟨(cornerRadius_le_iff hc hr).mpr hy.1, hc⟩
  have hm : MeasurableSet (cube d) := by
    rw [cube, pi_univ_Icc]
    exact measurableSet_Icc
  have ha : a ≤ (1 : Point d) := fun _ => sub_le_self _ hr
  rw [Measure.real, uniformCube_eq_volume_restrict, Measure.restrict_apply' hm,
    he, Real.volume_Icc_pi_toReal ha]
  simp [a]

theorem origin_cone_cdf (d : ℕ) {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) (hzL : z ≤ L) :
    ((uniformCube d).map (fun x => L*‖x‖)).real (Iic z) = (z/L)^d := by
  have hm : MeasurableSet (cube d) := by
    rw [cube, pi_univ_Icc]
    exact measurableSet_Icc
  have he : (cubeLaw d).map Subtype.val = uniformCube d := by
    rw [cubeLaw, map_comap_subtype_coe hm, uniformCube_eq_volume_restrict]
  have hp : Measurable (fun x : Point d => L*‖x‖) := measurable_const.mul measurable_norm
  rw [Measure.real, Measure.map_apply hp measurableSet_Iic, ← he,
    Measure.map_apply measurable_subtype_coe (hp measurableSet_Iic)]
  have hs : (Subtype.val : UnitCube d → Point d) ⁻¹'
      ((fun x => L*‖x‖) ⁻¹' Iic z) = {y | dist y (origin d) ≤ z/L} := by
    ext y
    change L*‖(y:Point d)‖ ≤ z ↔ dist (y:Point d) 0 ≤ z/L
    rw [le_div_iff₀ hL, dist_zero_right, mul_comm]
  rw [hs]
  exact origin_cdf (div_nonneg hz hL.le) ((div_le_one hL).mpr hzL)

theorem cornerRadius_lower (hd : 0 < d) (x : Point d) : 1 - ‖x‖ ≤ cornerRadius x := by
  have h := (cornerRadius_lip d).dist_le_mul 0 x
  rw [Real.dist_eq, cornerRadius_zero hd, dist_zero_left, NNReal.coe_one, one_mul] at h
  exact sub_le_comm.mp (le_trans (le_abs_self _) h)

theorem cornerRadius_map (hd : 0 < d) :
    (uniformCube d).map (fun x => 1 - (cornerRadius x)^d) =
      volume.restrict (Icc (0:ℝ) 1) := by
  have hm : Measurable (fun x : Point d => 1 - (cornerRadius x)^d) :=
    measurable_const.sub (((cornerRadius_lip d).continuous.pow d).measurable)
  apply Measure.ext_of_Ici
  intro z
  rw [Measure.map_apply hm measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
  by_cases hz : 0 ≤ z
  · by_cases hz' : z ≤ 1
    · let r := (1-z) ^ ((d:ℝ)⁻¹)
      have h0 : 0 ≤ r := Real.rpow_nonneg (sub_nonneg.mpr hz') _
      have hr : r^d = 1-z := Real.rpow_inv_natCast_pow (sub_nonneg.mpr hz') hd.ne'
      have h1 : r ≤ 1 := (pow_le_pow_iff_left₀ h0 zero_le_one hd.ne').mp
        (by rw [hr, one_pow]; exact sub_le_self _ hz)
      have he : (fun x : Point d => 1 - (cornerRadius x)^d) ⁻¹' Ici z =
          {x | cornerRadius x ≤ r} := by
        ext x
        change z ≤ 1 - (cornerRadius x)^d ↔ cornerRadius x ≤ r
        rw [← pow_le_pow_iff_left₀ (show 0 ≤ cornerRadius x from norm_nonneg _) h0 hd.ne', hr]
        exact le_sub_comm
      have hi : Ici z ∩ Icc 0 1 = Icc z 1 := by
        ext x
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hz.trans h.1,h.2⟩⟩
      rw [he, hi, Real.volume_Icc, ← hr, ← cornerRadius_cdf d h0 h1, ofReal_measureReal]
    · have he : (fun x : Point d => 1 - (cornerRadius x)^d) ⁻¹' Ici z = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hz' (le_trans hx (sub_le_self _ (pow_nonneg (norm_nonneg _) _)))
      have hi : Ici z ∩ Icc 0 1 = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hz' (le_trans h.1 h.2.2)
      rw [he, hi, measure_empty, measure_empty]
  · have he : (fun x : Point d => 1 - (cornerRadius x)^d) ⁻¹' Ici z =ᵐ[uniformCube d] univ := by
      filter_upwards [ae_cube d] with x hx
      exact propext ⟨fun _ => mem_univ x, fun _ => (le_of_not_ge hz).trans
        (cornerRadius_prob_mem hx).1⟩
    have hi : Icc 0 1 ⊆ Ici z := fun _ h => (le_of_not_ge hz).trans h.1
    rw [measure_congr he, measure_univ, inter_eq_right.mpr hi, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

end
end ConstrainedZeta.Hidden.Endpoint
