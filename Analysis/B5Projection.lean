import Analysis.B5Atoms

/-! Projecting a finite weighted candidate distribution onto its distinct failure patterns. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

variable {ι : Type*}

/-- The mass of a pattern is the total weight of candidates with that pattern on B. -/
def project (D : Finset ι) (w : ι → ℝ) (F : ι → Labels) (B : Labels) : Law :=
  fun H => ∑ i ∈ D, if F i ∩ B = H then w i else 0

variable {D : Finset ι} {w : ι → ℝ} {F : ι → Labels} {B S T : Labels}

private theorem project_term_nonneg {H : Labels} (hw : ∀ i ∈ D, 0 ≤ w i) :
    ∀ i ∈ D, 0 ≤ (if F i ∩ B = H then w i else 0) := by
  intro i hi
  split
  · exact hw i hi
  · exact le_rfl

theorem atom_project (hSB : S ⊆ B) :
    atom B (project D w F B) S T = ∑ i ∈ D, if F i ∩ S = T then w i else 0 := by
  unfold atom project
  calc
    _ = ∑ H ∈ B.powerset, ∑ i ∈ D,
        if H ∩ S = T then (if F i ∩ B = H then w i else 0) else 0 := by
      apply sum_congr rfl
      intro H _
      by_cases h : H ∩ S = T <;> simp [h]
    _ = ∑ i ∈ D, ∑ H ∈ B.powerset,
        if H ∩ S = T then (if F i ∩ B = H then w i else 0) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single_of_mem (F i ∩ B) (mem_powerset.mpr inter_subset_right)]
      · rw [inter_assoc, inter_eq_right.mpr hSB, if_pos rfl]
      · intro H _ hH
        simp [Ne.symm hH]

theorem project_isLaw (hw : ∀ i ∈ D, 0 ≤ w i) (hMass : ∑ i ∈ D, w i = 1) :
    IsLaw B.powerset (project D w F B) := by
  constructor
  · intro H _
    exact sum_nonneg (project_term_nonneg hw)
  · calc
      _ = atom B (project D w F B) ∅ ∅ := by simp [atom]
      _ = ∑ i ∈ D, w i := by
        rw [atom_project (empty_subset B)]
        simp
      _ = 1 := hMass

theorem support_project (hw : ∀ i ∈ D, 0 ≤ w i) :
    support B (project D w F B) =
      (D.filter (fun i => 0 < w i)).image (fun i => F i ∩ B) := by
  ext H
  rw [mem_support, project, sum_pos_iff_of_nonneg (project_term_nonneg hw)]
  constructor
  · rintro ⟨_, i, hi, hPos⟩
    by_cases h : F i ∩ B = H
    · exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, by simpa [h] using hPos⟩, h⟩
    · simp [h] at hPos
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hiD, hiW⟩ := mem_filter.mp hi
    exact ⟨inter_subset_right, i, hiD, by rw [if_pos rfl]; exact hiW⟩

theorem pass_project (hSB : S ⊆ B) :
    pass B (project D w F B) S = ∑ i ∈ D, if Disjoint (F i) S then w i else 0 := by
  unfold pass
  rw [atom_project hSB]
  simp_rw [disjoint_iff_inter_eq_empty]

end
end ConstrainedZeta.Hidden.B5