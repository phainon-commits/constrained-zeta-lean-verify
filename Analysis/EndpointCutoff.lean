import Analysis.EndpointCube
import Mathlib.Analysis.Complex.Exponential

/-! Volume II A §2.1. The cutoff integral bound on the unit cube. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

noncomputable section

open MeasureTheory

variable {d : ℕ} {L : NNReal} {f : Point d → ℝ} {x : Point d} {a B : ℝ}

/-- On the unit cube, any value above an attained zero is at most L. -/
theorem Admissible.amplitude_le (h : Admissible L f) (hzero : minimum f = 0)
    (hx : x ∈ cube d) (hxB : f x = B) : B ≤ (L : ℝ) := by
  obtain ⟨z, hz, hz0, _⟩ := h.attained
  rw [hzero] at hz0
  have hd : dist x z ≤ 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    have hxi := cube_eval_mem_Icc hx i
    have hzi := cube_eval_mem_Icc hz i
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hxi.1, hzi.2], by linarith [hxi.2, hzi.1]⟩
  have hlip := h.lip.dist_le_mul x hx z hz
  rw [Real.dist_eq, hxB, hz0, sub_zero] at hlip
  exact (le_abs_self B).trans (hlip.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (show 0 ≤ (L : ℝ) by positivity)))

/-- The upper estimate of (4) follows by splitting at the upper tail a ≤ f. -/
theorem Admissible.cutoff_integral_le (h : Admissible L f) (hL : 0 < L)
    (hx : x ∈ cube d) (hxB : f x = B) (hmax : ∀ y ∈ cube d, f y ≤ B)
    (hB : 0 < B) (_ha : 0 ≤ a) (haB : a ≤ B) (htL : B - a ≤ (L : ℝ)) (s : ℕ) :
    (∫ y, (1 - f y / B) ^ s ∂uniformCube d) ≤
      1 - ((B - a) / (L : ℝ)) ^ d + Real.exp (-(s : ℝ) * a / B) := by
  let F := h.law.meas.mk f
  let S := {y | a ≤ F y}
  let E := Real.exp (-(s : ℝ) * a / B)
  have hS : MeasurableSet S := measurableSet_le measurable_const h.law.meas.stronglyMeasurable_mk.measurable
  have hSae : {y | a ≤ f y} =ᵐ[uniformCube d] S := by
    filter_upwards [h.law.meas.ae_eq_mk] with y hy
    change (a ≤ f y) = (a ≤ F y)
    rw [hy]
  have htail := upper_tail hL h.lip hx hxB (sub_nonneg.mpr haB) htL
  rw [sub_sub_cancel, measureReal_congr hSae] at htail
  have hbase (y : Point d) (hy : y ∈ cube d) : 0 ≤ 1 - f y / B ∧ 1 - f y / B ≤ 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hB).mpr (hmax y hy)),
      sub_le_self _ (div_nonneg (h.unit y hy).1 hB.le)⟩
  have hi : Integrable (fun y => (1 - f y / B) ^ s) (uniformCube d) := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (aestronglyMeasurable_const.sub (h.law.meas.div₀ aestronglyMeasurable_const)).pow s
    · filter_upwards [ae_cube d] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hbase y hy).1 s)]
      exact pow_le_one₀ (hbase y hy).1 (hbase y hy).2
  have hdom : Integrable (fun y => Sᶜ.indicator 1 y + E) (uniformCube d) :=
    ((integrable_const (1 : ℝ)).indicator hS.compl).add (integrable_const E)
  have hpoint : ∀ᵐ y ∂uniformCube d, (1 - f y / B) ^ s ≤ Sᶜ.indicator 1 y + E := by
    filter_upwards [ae_cube d, h.law.meas.ae_eq_mk] with y hy heq
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_notMem (show y ∉ Sᶜ by exact not_not_intro hyS), zero_add]
      change a ≤ F y at hyS
      change f y = F y at heq
      rw [← heq] at hyS
      have hbase' : 1 - f y / B ≤ Real.exp (-a / B) := calc
        _ ≤ 1 - a / B := sub_le_sub_left (div_le_div_of_nonneg_right hyS hB.le) 1
        _ ≤ _ := by simpa only [neg_div, neg_add_eq_sub] using Real.add_one_le_exp (-a / B)
      calc
        _ ≤ Real.exp (-a / B) ^ s := pow_le_pow_left₀ (hbase y hy).1 hbase' _
        _ = E := by rw [← Real.exp_nat_mul]; unfold E; congr 1; ring
    · rw [Set.indicator_of_mem (show y ∈ Sᶜ from hyS)]
      exact (pow_le_one₀ (hbase y hy).1 (hbase y hy).2).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
  calc
    _ ≤ ∫ y, Sᶜ.indicator 1 y + E ∂uniformCube d := integral_mono_ae hi hdom hpoint
    _ = 1 - (uniformCube d).real S + E := by
      have hind : Integrable (Sᶜ.indicator (1 : Point d → ℝ)) (uniformCube d) :=
        (integrable_const (1 : ℝ)).indicator hS.compl
      rw [integral_add hind (integrable_const E),
        integral_indicator_one hS.compl, measureReal_compl hS]
      simp
    _ ≤ _ := add_le_add (sub_le_sub_left htail 1) le_rfl

end

end ConstrainedZeta.Hidden.Endpoint
