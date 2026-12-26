import Analysis.EndpointPrincipal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Endpoint estimate (3), allowing the right endpoint and the Lipschitz
constant to vary with k. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Real Filter Topology
noncomputable section

variable {n s : ℕ → ℕ} {δ B a L v : ℕ → ℝ} {C : ℝ}

theorem control_orders
    (ha : ∀ᶠ i in atTop, 0 ≤ a i)
    (ht : Tendsto (fun i : ℕ => √(i:ℝ) * a i) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop, |(n i:ℝ)| ≤ C * √(i:ℝ)) :
    Tendsto (fun i => (n i:ℝ) * a i) atTop (𝓝 0) := by
  have hh := ht.const_mul C
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [ha] with i hi using mul_nonneg (Nat.cast_nonneg _) hi
  · filter_upwards [ha,hm] with i hi hm'
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm') hi

theorem model_ratio_scaled (d : ℕ)
    (hb : ∀ᶠ i in atTop, 0 < δ i ∧ δ i < B i ∧ 0 < L i ∧ a i = √(δ i/B i))
    (ht : Tendsto (fun i : ℕ => √(i:ℝ) * a i) atTop (𝓝 0))
    (hw : Tendsto (fun i : ℕ => (i:ℝ)*a i) atTop atTop)
    (ho : ∀ᶠ i in atTop, |(n i:ℝ)-i| ≤ C * √(i:ℝ) ∧ (s i:ℝ) ≤ C * √(i:ℝ)) :
    Tendsto (fun i => model (n i) (s i) (d+1) (L i) (δ i) (B i) /
      principal i (d+1) (δ i) (B i) (L i)) atTop (𝓝 1) := by
  have hp : ∀ᶠ i in atTop, 0 ≤ a i := by
    filter_upwards [hb] with i hi
    rw [hi.2.2.2]
    exact sqrt_nonneg _
  have ha : Tendsto a atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hp ?_
    filter_upwards [hp,eventually_ge_atTop 1] with i hi hi'
    have hx : (1:ℝ) ≤ i := by exact_mod_cast hi'
    exact le_mul_of_one_le_left hi (Real.one_le_sqrt.mpr hx)
  have hs := control_orders hp ht (n := s) (C := C) (by
    filter_upwards [ho] with i hi
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hi.2)
  have hs' := hs.mul ha
  rw [zero_mul] at hs'
  have he : Tendsto (fun i => (n i:ℝ)*a i - (i:ℝ)*a i) atTop (𝓝 0) := by
    have hh := ht.const_mul C
    rw [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ _ (𝓝 (0:ℝ)) by
      simpa only [neg_zero] using hh.neg) hh
    · filter_upwards [ho,hp] with i hi h
      rw [← sub_mul, ← mul_assoc, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mp hi.1).1 h
    · filter_upwards [ho,hp] with i hi h
      rw [← sub_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_le.mp hi.1).2 h
  have hu : Tendsto (fun i => (n i:ℝ)*a i) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hw.eventually (eventually_ge_atTop (b+1)),
      he.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with i hi h
    linarith
  have hn := (he.mul ha).add (ht.pow 2)
  norm_num only [zero_mul, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, ne_eq, add_zero] at hn
  refine model_ratio d (n := n) (s := s) ?_ ha hu ?_ ?_ he
  · filter_upwards [hb] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,rfl⟩
  · apply hn.congr'
    filter_upwards with i
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    ring
  · apply hs'.congr'
    filter_upwards with i
    ring

end
end ConstrainedZeta.Hidden.Endpoint
