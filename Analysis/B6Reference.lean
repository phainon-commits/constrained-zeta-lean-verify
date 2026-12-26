import Analysis.B6Orders

/-! Reference laws, the loss of identifiability with only one order, and
the opposite obstruction for pointwise errors at a degenerate reference. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5
noncomputable section

variable {B I : Labels} {J : Finset ℕ} {p q : Law} {k j r i : ℕ} {ε : ℝ}

def flat (B : Labels) : Law :=
  project B (fun _ => 1/(B.card:ℝ)) (fun i => {i}) B

theorem flat_ref (hb : B.Nonempty) : singleRef B (flat B) := by
  have h : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  unfold flat
  refine ⟨project_isLaw (by intros; positivity) (by
    rw [sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀ h.ne']),?_⟩
  intro H hH
  rw [support_project (by intros; positivity)] at hH
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hH
  have hi' := (mem_filter.mp hi).1
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi'),card_singleton]

theorem flat_mass (hi : i ∈ B) : flat B {i} = 1/(B.card:ℝ) := by
  unfold flat project
  rw [sum_eq_single_of_mem i hi,inter_eq_left.mpr (singleton_subset_iff.mpr hi),if_pos rfl]
  intro j hj hn
  simp [inter_eq_left.mpr (singleton_subset_iff.mpr hj),hn]

theorem flat_pass (hb : B.Nonempty) (hi : I ⊆ B) :
    pass B (flat B) I = 1 - (I.card:ℝ)/B.card := by
  have h : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  rw [flat,pass_project hi,← sum_filter]
  have eq : B.filter (fun i => Disjoint ({i} : Labels) I) = B \ I := by
    ext i
    simp
  rw [eq,sum_const,nsmul_eq_mul,card_sdiff_of_subset hi,Nat.cast_sub (card_le_card hi)]
  field_simp

/-- Single-order tests only see a mixture of the empty and full patterns. -/
def endpoints (B : Labels) (k : ℕ) : Law := fun H =>
  (if H = ∅ then 1 - (k:ℝ)/B.card else 0) + (if H = B then (k:ℝ)/B.card else 0)

theorem one_order (hk : 1 ≤ k) (hlt : k < B.card) :
    singleRef B (flat B) ∧ IsLaw B.powerset (endpoints B k) ∧
    pass B (endpoints B k) B = 1 - (k:ℝ)/B.card ∧ 0 < pass B (endpoints B k) B ∧
    ∀ I ⊆ B, I.card = k → pass B (endpoints B k) I = pass B (flat B) I := by
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have hpos : 0 < 1 - (k:ℝ)/B.card :=
    sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast hlt))
  have he : pass B (endpoints B k) B = 1 - (k:ℝ)/B.card := by
    rw [pass_full]
    simp [endpoints,Ne.symm hb.ne_empty]
  refine ⟨flat_ref hb,⟨?_,?_⟩,he,he.symm ▸ hpos,?_⟩
  · intro H _
    unfold endpoints
    split_ifs <;> positivity
  · unfold endpoints
    rw [sum_add_distrib]
    simp
  · intro I hi heq
    have hn : I ≠ ∅ := (card_pos.mp (by omega : 0 < I.card)).ne_empty
    rw [flat_pass hb hi,heq,pass,atom,← sum_filter]
    have ha : ∅ ∈ B.powerset.filter (fun H => H ∩ I = ∅) := by simp
    have hz : B ∉ B.powerset.filter (fun H => H ∩ I = ∅) := by
      simp [inter_eq_right.mpr hi,hn]
    unfold endpoints
    rw [sum_add_distrib]
    simp [ha,hz]

theorem full_le_pass (hq : IsLaw B.powerset q) (I : Labels) :
    pass B q B ≤ pass B q I := by
  rw [pass_full,pass,atom]
  have ha : ∅ ∈ B.powerset := by simp
  have h := single_le_sum (f := fun H => if H ∩ I = ∅ then q H else 0)
    (fun H hH => by split <;> first | exact hq.1 H hH | exact le_rfl) ha
  simpa using h

/-- A single impossible test already bounds the all-pass probability. -/
theorem zero_test (hq : IsLaw B.powerset q) (he : closeEach B p q J ε)
    (hi : I ⊆ B) (hr : I.card ∈ J) (hz : pass B p I = 0) : pass B q B ≤ ε := by
  have h := (abs_le.mp (he I hi hr)).2
  rw [hz,sub_zero] at h
  exact (full_le_pass hq I).trans h

/-- When all reference mass is at one singleton, every retained positive
order has a test containing that label. -/
theorem degenerate (hp : IsLaw B.powerset p) (hi : i ∈ B)
    (hd : ∀ H ∈ support B p, H = {i}) (hq : IsLaw B.powerset q)
    (he : closeEach B p q J ε) (hr : r ∈ J) (hlo : 1 ≤ r) (hhi : r ≤ B.card) :
    pass B q B ≤ ε := by
  obtain ⟨I,his,hb,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
    (by simpa using hlo : ({i} : Labels).card ≤ r) hhi
  apply zero_test hq he hb (hc.symm ▸ hr)
  apply le_antisymm (le_of_not_gt _) (atom_nonneg hp _ _)
  intro h
  obtain ⟨H,hH,heq⟩ := (atom_pos_iff hp).mp h
  rw [hd H hH, inter_eq_left.mpr his] at heq
  exact (singleton_nonempty i).ne_empty heq

end
end ConstrainedZeta.Hidden.B6
