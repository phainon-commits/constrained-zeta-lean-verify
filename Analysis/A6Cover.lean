import Analysis.A6Excess
import Analysis.A6Sweep
import Analysis.A6Dyadic
import Analysis.A6Scale

/-! Volume II A6, multiscale finite certificate with the stated coefficient. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace Ω]
  {π : Measure Ω} [IsProbabilityMeasure π] {A d γ τ : ℝ} {L : NNReal} {b : Ω → X → ℝ}

/-- Finite sets in place of lists already remove all repetitions. -/
theorem PackingBound.A6 (hp : PackingBound X A d) (hA : 1 ≤ A) (hd : 0 < d)
    (hL : 1 ≤ (L:ℝ)) (hl : ∀ a, LipschitzWith L (b a))
    (hb : ∀ a x, b a x ≤ 1) (hτ : 0 ≤ τ) (hγ : τ < γ)
    (hm : ∀ x, γ ≤ averageViolation π b x) :
    ∃ S : Finset Ω, (S.card:ℝ) ≤ (3+2*(d+1)*Real.log 2) *
        (A*(L:ℝ)^d)^(1/(d+1)) * (γ-τ)^(-d/(d+1)) ∧
      ∀ x, ∃ a ∈ S, τ < b a x := by
  classical
  have hΔ : 0 < γ - τ := sub_pos.mpr hγ
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hLp : 0 < (L:ℝ) := zero_lt_one.trans_le hL
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  rcases isEmpty_or_nonempty X with hX | hne
  · exact ⟨∅,by simp only [card_empty, Nat.cast_zero]; positivity,fun x => (hX.false x).elim⟩
  obtain ⟨x₀⟩ := hne
  let g := excess b τ
  have hi := fun x => excess_average hτ hγ hb (hm x)
  have hmeas (x : X) : AEMeasurable (fun a => g a x) π := (hi x).2.1.aemeasurable
  have hgb (a : Ω) (x : X) : g a x ≤ 1 :=
    max_le ((sub_le_self _ hτ).trans (hb a x)) zero_le_one
  have hg := excess_lip τ hl
  let h := (A*(L:ℝ)^d*(γ-τ))^(1/(d+1))
  let H := h/(γ-τ)
  have hΔ1 := (sub_le_self _ hτ).trans (hi x₀).1
  obtain ⟨hh,hH,he,he'⟩ := scale_facts hA hL hd hΔ hΔ1
  have hHp : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨U,hu,hu'⟩ := hp.large_hits hA hL hh hg hgb
  let N := ⌈2*H⌉₊
  let s (j : Fin N) := level h j.val
  let q (j : Fin N) := quota H j.val
  have hs (j : Fin N) : 0 < s j := div_pos hh (by positivity)
  have hq (j : Fin N) : 0 < q j := div_pos (by positivity) (by positivity)
  obtain ⟨V,hv,hv'⟩ := hp.sweep hA hL hg hgb hmeas s q hs hq (draws H d)
    hHp.le (fun j => level_loss hA hL hd hh hH he j.val)
  refine ⟨U ∪ V, ?_, ?_⟩
  · have hU : (U.card : ℝ) ≤ H := hu.trans_eq he.symm
    have hcard : ((U ∪ V).card:ℝ) ≤ (U.card:ℝ) + V.card := by
      exact_mod_cast card_union_le U V
    refine hcard.trans ((add_le_add hU hv).trans ?_)
    rw [show H + ((draws H d:ℝ) + H) = 2*H + (draws H d:ℝ) by ring]
    refine (draws_budget hH hd).trans_eq ?_
    rw [he']
    ring
  · intro x
    have ht : ∀ a, 0 < g a x → τ < b a x := by
      intro a ha
      exact sub_pos.mp ((lt_max_iff.mp ha).resolve_right (lt_irrefl _))
    by_cases hex : ∃ a, h ≤ g a x
    · obtain ⟨a,ha,ha'⟩ := hu' x hex
      exact ⟨a,mem_union_left _ ha,ht a ha'⟩
    have hbound (a : Ω) : g a x ∈ Set.Icc (0:ℝ) h :=
      ⟨le_max_right _ _, (lt_of_not_ge (fun hax => hex ⟨a,hax⟩)).le⟩
    have hn : 2*(h/(γ-τ)) ≤ (N:ℝ) := Nat.le_ceil _
    obtain ⟨j,hj,hmass⟩ := dyadic_hit_ae π (hmeas x) hh hΔ hbound (hi x).2.2 hn
    obtain ⟨a,ha,ha'⟩ := hv' x ⟨⟨j,mem_range.mp hj⟩,hmass⟩
    exact ⟨a,mem_union_right _ ha,ht a ha'⟩

end
end ConstrainedZeta.Hidden.Endpoint
