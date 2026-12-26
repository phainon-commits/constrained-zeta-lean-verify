import Analysis.A7Variance

/-! Equality in the family of two-moment tests, from the exact distance law. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section
variable {X : Type*} [MetricSpace X]
  {L : NNReal} {c d a u : ℝ}

def cone (x : X) (L : NNReal) (a u : ℝ) (y : X) := a + min u ((L:ℝ) * dist y x)

theorem cone_sq (x y : X) (L : NNReal) (a u : ℝ) :
    (cone x L a u y - (a+u))^2 = kernel 2 u ((L:ℝ) * dist y x) := by
  unfold cone kernel
  split
  · next h => rw [min_eq_right h]; ring
  · next h => rw [min_eq_left (not_le.mp h).le]; ring

theorem cone_unit (x y : X) (L : NNReal) (ha : 0 ≤ a) (hu : 0 ≤ u) (hu1 : u ≤ 1-a) :
    cone x L a u y ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨add_nonneg ha (le_min hu (mul_nonneg (by positivity) dist_nonneg)),
    add_le_of_le_sub_left ((min_le_left _ _).trans hu1)⟩

theorem cone_eq (x : X) (L : NNReal) (a : ℝ) (hu : 0 ≤ u) : cone x L a u x = a := by
  simp [cone, min_eq_right hu]

theorem cone_lip (x : X) (L : NNReal) (a u : ℝ) : LipschitzWith L (cone x L a u) := by
  have hh : LipschitzWith L (fun z => (L:ℝ) * dist z x) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le y z x) (by positivity)
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [cone, cone, dist_add_left, min_comm u, min_comm u]
  exact (hh.min_const u).dist_le_mul _ _

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {x : X}

theorem cone_second (hd : 0 < d) (hL : 1 ≤ (L:ℝ)) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (he : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → μ.real {y | dist y x ≤ r} = r^d) (a : ℝ) :
    (∫ y, (cone x L a u y - (a+u))^2 ∂μ) =
      2 * u^(d+2)/((d+1)*(d+2)*(L:ℝ)^d) := by
  let g (y : X) := (L:ℝ)*dist y x
  have hp : 0 < (L:ℝ) := zero_lt_one.trans_le hL
  have hm : Measurable g := (show Continuous g by unfold g; fun_prop).measurable
  have hn : ∀ᵐ y ∂μ, 0 ≤ g y := Filter.Eventually.of_forall fun _ =>
    mul_nonneg hp.le dist_nonneg
  simp_rw [cone_sq]
  rw [kernel_two_exact μ hm hn hu]
  have hs := power_two (c := 1) hd hp hu
  rw [mul_one] at hs
  rw [← hs]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  have hr := he (t / (L:ℝ)) (div_nonneg ht.1 hp.le)
    ((div_le_one hp).mpr (ht.2.trans (hu1.trans hL)))
  have hset : {y | g y ≤ t} = {y | dist y x ≤ t/(L:ℝ)} := by
    ext y
    change (L:ℝ)*dist y x ≤ t ↔ _
    simp only [Set.mem_ofPred_eq, le_div_iff₀ hp, mul_comm (L:ℝ)]
  dsimp only
  rw [hset, hr, one_mul]

end
end ConstrainedZeta.Hidden.Endpoint
