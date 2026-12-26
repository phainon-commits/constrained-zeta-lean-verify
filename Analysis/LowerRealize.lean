import Analysis.LowerBalance
import Analysis.LowerRadialMap
import Analysis.EndpointCube

/-! Realize an arbitrary accepted set of atoms on a common cube. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section
variable {d k : ℕ} {L δ a B η R t : ℝ} {M : NNReal}

theorem realize_joined {μ : Measure ℝ} [IsFiniteMeasure μ] (hd : 0 < d) (hL : 0 < L)
    (hδ : δ ≤ a) (ha : a ≤ B) (hη : 0 ≤ η) (hR : 0 ≤ R) (hr : d*δ/L ≤ R)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) (ht : μ.real (Ici a) ≤ η^d)
    (hm : μ.real univ + fillMass d L δ a B η + R = 1) :
    ∃ f : Point d → ℝ, LipschitzOnWith (NNReal.mk L hL.le) f (cube d) ∧
      (∀ x ∈ cube d, f x ∈ Icc δ B) ∧ f 0 = δ ∧
      (∀ x ∈ cube d, ‖x‖ ≤ δ/L → f x = δ) ∧
      (uniformCube d).map f = joinedLaw μ d L δ a B η R := by
  let ν := joinedLaw μ d L δ a B η R
  have : IsProbabilityMeasure ν := joinedLaw_prob hL hδ ha hη hR hm
  have hs' : ∀ᵐ x ∂ν, x ∈ Icc δ B := joinedLaw_support hδ ha hs d L η R
  have ht' : ∀ x y : ℝ, δ ≤ x → x < y → y ≤ B →
      tailRoot ν d y + (y-x)/L ≤ tailRoot ν d x := joinedLaw_slope hd hL hδ ha hη ht
  have hp : d*δ/L ≤ ν.real (Iic δ) := hr.trans (joinedLaw_plateau μ d L δ a B η hR)
  have hB := hδ.trans ha
  exact ⟨radialMap ν δ d, radialMap_lip hd hB hL hs' ht',fun _ hx => radialMap_mem hB hs' hx,
    radialMap_zero hd hB hs',fun _ hx hn => radialMap_plateau hd hB hs' hp hx hn,
    radialMap_map hd hB hL hs' ht'⟩

private theorem scale_properties {f : Point d → ℝ} {m : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hM : (M:ℝ) = t * L) (hB : t * B ≤ 1)
    (hl : LipschitzOnWith (NNReal.mk L hL.le) f (cube d))
    (hr : ∀ x ∈ cube d, f x ∈ Icc m B) (hm : 0 ≤ m) (hf : f 0 = m) :
    Admissible M (fun x => t*f x) ∧ minimum (fun x => t*f x) = t*m := by
  constructor
  · constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ht, ← Real.dist_eq, hM, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl.dist_le_mul _ hx _ hy) ht.le
    · intro x hx
      exact ⟨mul_nonneg ht.le (hm.trans (hr x hx).1),
        (mul_le_mul_of_nonneg_left (hr x hx).2 ht.le).trans hB⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨0, (origin d).property, congrArg (t * ·) hf⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (hr x hx).1 ht.le

private theorem scaled_moment {f : Point d → ℝ} (hL : 0 < L)
    (hl : LipschitzOnWith (NNReal.mk L hL.le) f (cube d)) (t : ℝ) (j : ℕ) :
    moment (uniformCube d) (fun x => t*f x) j =
      t^j * ∫ x, x^j ∂(uniformCube d).map f := by
  have hf : AEMeasurable f (uniformCube d) := by
    rw [uniformCube_eq_volume_restrict]
    apply hl.continuousOn.aemeasurable
    rw [cube,pi_univ_Icc]
    exact measurableSet_Icc
  rw [moment,integral_map hf (show Continuous (fun x : ℝ => x^j) by fun_prop).aestronglyMeasurable]
  simp only [mul_pow, integral_const_mul]

theorem realize_gap {f g : Point d → ℝ}
    (hL : 0 < L) (ht : 0 < t) (hM : (M:ℝ) = t * L) (hB : t * B ≤ 1) (hδ : 0 ≤ δ)
    (hlf : LipschitzOnWith (NNReal.mk L hL.le) f (cube d))
    (hlg : LipschitzOnWith (NNReal.mk L hL.le) g (cube d))
    (hrf : ∀ x ∈ cube d, f x ∈ Icc 0 B) (hrg : ∀ x ∈ cube d, g x ∈ Icc δ B)
    (hf : f 0 = 0) (hg : g 0 = δ)
    (hm : ∀ i : ℕ, i ≤ k → (∫ x, x^i ∂(uniformCube d).map f) =
      (∫ x, x^i ∂(uniformCube d).map g)) :
    t*δ ∈ gaps d M k := by
  obtain ⟨hf',hf0⟩ := scale_properties hL ht hM hB hlf hrf le_rfl hf
  obtain ⟨hg',hg0⟩ := scale_properties hL ht hM hB hlg hrg hδ hg
  rw [mul_zero] at hf0
  refine ⟨_,_,hf',hg',hf0,?_,hg0⟩
  intro i _ hi
  rw [scaled_moment hL hlf,scaled_moment hL hlg, hm i hi]

end
end ConstrainedZeta.Hidden.Endpoint
