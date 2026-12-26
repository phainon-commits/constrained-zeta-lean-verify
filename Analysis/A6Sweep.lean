import Analysis.A6Nets
import Analysis.A6Sample

/-! Shared rounding on every layer at once. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace Ω] {π : Measure Ω}
  [IsProbabilityMeasure π] {g : Ω → X → ℝ}
  {A d H : ℝ} {L : NNReal} {N : ℕ}

theorem PackingBound.sweep (hp : PackingBound X A d) (hA : 1 ≤ A)
    (hL : 1 ≤ (L:ℝ)) (hl : ∀ a, LipschitzWith L (g a))
    (hb : ∀ a x, g a x ≤ 1) (hm : ∀ x, AEMeasurable (fun a => g a x) π)
    (s q : Fin N → ℝ) (hs : ∀ j, 0 < s j) (hq : ∀ j, 0 < q j) (n : ℕ)
    (hH : 0 ≤ H)
    (hbgt : ∀ j, A * (s j / L)^(-d) * Real.exp (-(n:ℝ)*q j) ≤ H/2^(j.val+1)) :
    ∃ U : Finset Ω, (U.card:ℝ) ≤ n + H ∧
      ∀ x, (∃ j, q j ≤ π.real {a | s j ≤ g a x}) → ∃ a ∈ U, 0 < g a x := by
  classical
  let S (j : Fin N) : Set X := {x | q j ≤ π.real {a | s j ≤ g a x}}
  have hunit (j : Fin N) (x : X) (hx : x ∈ S j) : s j ≤ 1 := by
    by_contra! ht
    have hempty : {a | s j ≤ g a x} = ∅ := by
      ext a
      simp [(hb a x).trans_lt ht |>.not_ge]
    change q j ≤ π.real {a | s j ≤ g a x} at hx
    rw [hempty, measureReal_empty] at hx
    exact (hq j).not_ge hx
  choose T hT hcard hcov using fun j => hp.threshold_net hA hL (hs j) (S j) (hunit j)
  let I := Σ j : Fin N, ↥(T j)
  let E (i : I) := {a | s i.1 ≤ g a i.2.val}
  have hmeas (i : I) : NullMeasurableSet (E i) π := nullMeasurableSet_le aemeasurable_const (hm _)
  have hmass (i : I) : q i.1 ≤ π.real (E i) := hT i.1 i.2.property
  obtain ⟨U,hu,hhit⟩ := shared_sample π E (fun i => q i.1) hmeas
    (fun i => hq i.1) hmass n
  refine ⟨U, hu.trans (add_le_add_right ?_ _), ?_⟩
  · dsimp only [I]
    rw [Fintype.sum_sigma]
    refine le_trans (sum_le_sum ?_) (budget_sum hH N)
    intro j _
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (hcard j) (Real.exp_pos _).le) (hbgt j)
  · rintro x ⟨j,hj⟩
    obtain ⟨y,hy,hxy⟩ := hcov j x hj
    obtain ⟨a,ha,ha'⟩ := hhit ⟨j,⟨y,hy⟩⟩
    exact ⟨a,ha,hit_near (zero_lt_one.trans_le hL) hl hxy ha'⟩

end
end ConstrainedZeta.Hidden.Endpoint
