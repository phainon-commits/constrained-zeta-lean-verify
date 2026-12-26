import Analysis.A7Packing

/-! Volume II A6. Packing and strict coverage at every threshold. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Finset
noncomputable section

variable {X Ω : Type*} [MetricSpace X] {A d t : ℝ} {L : NNReal}
  {g : Ω → X → ℝ}

theorem hit_near (hL : 0 < (L:ℝ)) (hl : ∀ a, LipschitzWith L (g a)) {a : Ω}
    {x y : X} (hxy : dist x y < t / L) (ha : t ≤ g a y) : 0 < g a x := by
  have hi := (hl a).dist_le_mul x y
  rw [Real.dist_eq] at hi
  have hd := (lt_div_iff₀ hL).mp hxy
  rw [mul_comm] at hd
  linarith [(abs_le.mp hi).1]

theorem PackingBound.threshold_net (hp : PackingBound X A d)
    (hA : 1 ≤ A) (hL : 1 ≤ (L:ℝ)) (ht : 0 < t)
    (S : Set X) (hs : ∀ x ∈ S, t ≤ 1) :
    ∃ T : Finset X, (T : Set X) ⊆ S ∧ (T.card:ℝ) ≤ A * (t / L)^(-d) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < t / L := by
  have hLp := zero_lt_one.trans_le hL
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨T,hT,_,hc,hcover⟩ := hp.exists_separated_open_net
      (div_pos ht hLp) ((div_le_one hLp).mpr ((hs x hx).trans hL)) S
    exact ⟨T,hT,hc,hcover⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    have hAp := zero_lt_one.trans_le hA
    exact ⟨∅, by simp, by simp only [card_empty, Nat.cast_zero]; positivity, by simp⟩

theorem PackingBound.large_hits (hp : PackingBound X A d) (hA : 1 ≤ A)
    (hL : 1 ≤ (L:ℝ)) (ht : 0 < t) (hl : ∀ a, LipschitzWith L (g a))
    (hb : ∀ a x, g a x ≤ 1) :
    ∃ U : Finset Ω, (U.card:ℝ) ≤ A * (L:ℝ)^d * t^(-d) ∧
      ∀ x, (∃ a, t ≤ g a x) → ∃ a ∈ U, 0 < g a x := by
  classical
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨T,hT,hc,hcover⟩ := hp.threshold_net hA hL ht {x | ∃ a, t ≤ g a x}
    (by rintro x ⟨a,ha⟩; exact ha.trans (hb _ _))
  have hex (x : ↥T) : ∃ a, t ≤ g a x := hT x.property
  choose label hlabel using hex
  refine ⟨univ.image label, ?_, ?_⟩
  · have hcard : (univ.image label).card ≤ T.card := by
      simpa using (card_image_le (f := label) (s := univ))
    refine le_trans (Nat.cast_le.mpr hcard) (hc.trans_eq ?_)
    rw [Real.div_rpow ht.le hLp.le, Real.rpow_neg hLp.le, div_inv_eq_mul]
    ring
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx
    let p : ↥T := ⟨y,hy⟩
    exact ⟨label p, mem_image_of_mem _ (mem_univ _), hit_near hLp hl hxy (hlabel p)⟩

theorem budget_sum {H : ℝ} (hH : 0 ≤ H) (N : ℕ) :
    ∑ j : Fin N, H/(2:ℝ)^(j.val+1) ≤ H := by
  have he (n : ℕ) : ∑ j ∈ range n, H/(2:ℝ)^(j+1) = H - H/2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => H/(2:ℝ)^(j+1)), he]
  exact sub_le_self _ (by positivity)

end
end ConstrainedZeta.Hidden.Endpoint
