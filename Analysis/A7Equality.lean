import Analysis.A7Cone
import Analysis.A7Cube
import Analysis.A7Mix

/-! Sharpness by the uniform cube with an atom at the opposite corner. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

theorem A7_equality {d : ℕ} {L : NNReal} {a u c : ℝ}
    (hd : 0 < d) (hL : 1 ≤ (L:ℝ)) (ha : 0 ≤ a) (hu : 0 ≤ u) (hu1 : u ≤ 1-a)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    let ν := mix (cubeLaw d) (corner d) c
    let f := cone (origin d) L a u
    IsProbabilityMeasure ν ∧ BallMass ν c (d:ℝ) ∧
    LipschitzWith L f ∧ (∀ x, f x ∈ Set.Icc a 1) ∧ f (origin d) = a ∧
    variance ν f + ((∫ x, f x ∂ν) - a - u)^2 =
      2*c*u^((d:ℝ)+2)/(((d:ℝ)+1)*((d:ℝ)+2)*(L:ℝ)^(d:ℝ)) := by
  let ν := mix (cubeLaw d) (corner d) c
  let f := cone (origin d) L a u
  have hprob : IsProbabilityMeasure ν := mix_prob _ _ hc.le hc1
  have hm : BallMass (cubeLaw d) 1 (d:ℝ) := by
    intro x r hr hr1
    rw [one_mul, Real.rpow_natCast]
    exact cube_ball x hr hr1
  have hl : LipschitzWith L f := cone_lip _ _ _ _
  have hf (x : UnitCube d) : f x ∈ Set.Icc (0:ℝ) 1 := cone_unit _ _ _ ha hu hu1
  refine ⟨hprob,mix_ball _ hc.le hm,hl,fun x => ⟨?_,(hf x).2⟩,cone_eq _ _ _ hu,?_⟩
  · exact le_add_of_nonneg_right (le_min hu (mul_nonneg L.coe_nonneg dist_nonneg))
  have hv : UnitLaw ν f :=
    ⟨hl.continuous.aestronglyMeasurable,Filter.Eventually.of_forall hf⟩
  have hw : UnitLaw (cubeLaw d) f :=
    ⟨hl.continuous.aestronglyMeasurable,Filter.Eventually.of_forall hf⟩
  have ht := hu1.trans (sub_le_self _ ha)
  have hp : (f (corner d) - (a+u))^2 = 0 := by
    simp [f,cone,dist_corner hd,min_eq_left (ht.trans hL)]
  have hj : Measurable (fun y => (f y - (a+u))^2) :=
    (hl.continuous.measurable.sub measurable_const).pow_const _
  have he (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      (cubeLaw d).real {x | dist x (origin d) ≤ r} = r^(d:ℝ) := by
    rw [Real.rpow_natCast]
    exact origin_cdf hr hr1
  have heq := cone_second (by exact_mod_cast hd : 0 < (d:ℝ)) hL hu ht he a
  have hmi := mix_integral _ (corner d) hc.le (hw.integrable_shift_sq (a+u)) hj hp
  rw [hv.center, ← sub_sub, heq] at hmi
  exact hmi.trans (by ring)

end
end ConstrainedZeta.Hidden.Endpoint
