import Analysis.B6Exact
import Analysis.SlabCube

/-! Two qualifications in Volume II B §4. Repetition reveals lower-order
hard tests, and null all-pass mass alone does not exclude an isolated point. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5 MeasureTheory
noncomputable section

/-- The hard product test, retaining the original list of occurrences. -/
def hardList (B : Labels) (p : Law) (L : List ℕ) : ℝ :=
  ∑ H ∈ B.powerset, p H * (L.map (fun i => if i ∈ H then (0:ℝ) else 1)).prod

theorem hardList_pass (B : Labels) (p : Law) (L : List ℕ) :
    hardList B p L = pass B p L.toFinset := by
  refine sum_congr rfl fun H _ => ?_
  have h : (L.map (fun i => if i ∈ H then (0:ℝ) else 1)).prod =
      if Disjoint H L.toFinset then 1 else 0 := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.prod_cons,ih,List.toFinset_cons,disjoint_insert_right]
      by_cases hi : i ∈ H <;> simp [hi]
  simp only [h,disjoint_iff_inter_eq_empty]
  split <;> simp

theorem repeated_order_iff {B : Labels} {p q : Law} {k : ℕ}
    (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q) :
    (∀ L : List ℕ, L.length = k → (∀ i ∈ L, i ∈ B) →
      hardList B p L = hardList B q L) ↔ Match B k p q := by
  constructor
  · intro h I hi hc
    rcases I.eq_empty_or_nonempty with rfl|hn
    · rw [pass_empty hp,pass_empty hq]
    obtain ⟨i,hit⟩ := hn
    let L := I.toList ++ List.replicate (k-I.card) i
    have he : L.toFinset = I := by
      ext x
      simp only [L,List.mem_toFinset,List.mem_append,mem_toList,List.mem_replicate]
      constructor
      · rintro (hx|⟨_,rfl⟩)
        · exact hx
        · exact hit
      · exact Or.inl
    have hlen : L.length = k := by simp [L]; omega
    have eq := h L hlen (fun x hx => hi (by rw [← he]; exact List.mem_toFinset.mpr hx))
    rwa [hardList_pass,hardList_pass,he] at eq
  · intro hm L hl h
    rw [hardList_pass,hardList_pass]
    exact hm _ (fun i hi => h i (List.mem_toFinset.mp hi)) (L.toFinset_card_le.trans hl.le)

/-- The continuous violation |x| on the unit interval is zero at one point
even though its zero set has probability zero. -/
theorem isolated_zero :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∃ x ∈ Set.Icc (0:ℝ) 1, f x = 0) ∧
      (volume.restrict (Set.Icc (0:ℝ) 1)) {x | f x = 0} = 0 := by
  refine ⟨fun x => ‖x‖,lipschitzWith_one_norm,?_,⟨0,by simp,by simp⟩,?_⟩
  · intro x hx
    simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx
  · have he : {x : ℝ | ‖x‖ = 0} = {0} := by ext; simp
    rw [he]
    simp

end
end ConstrainedZeta.Hidden.B6
