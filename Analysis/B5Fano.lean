import Analysis.B5Design

/-! The Fano plane gives eight modes on each side, with all-pass mass 8/15. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

def fanoPoints : Labels := {0,1,2,3,4,5,6}

def fanoBlocks : Finset Labels :=
  {{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}}

theorem fano_design : SymmetricTwoDesign fanoPoints fanoBlocks 3 1 where
  block_subset := by decide
  block_card := by decide
  symmetric := by decide
  points := by decide
  pairs := by decide
  positive_index := by decide
  index_lt := by decide
  block_lt := by decide

theorem fano_pass : pass fanoPoints (designMu fanoPoints fanoBlocks 3) fanoPoints = 8 / 15 := by
  have hc : fanoPoints.card = 7 := by decide
  have hn : (∅ : Labels) ∉ fanoBlocks := by decide
  rw [pass_full, designMu, if_neg hn, if_pos rfl, designTotal, hc]
  norm_num

theorem fano_mode_counts :
    (support fanoPoints (designNu fanoPoints 3 1)).card = 8 ∧
    (support fanoPoints (designMu fanoPoints fanoBlocks 3)).card = 8 := by
  have hc : fanoPoints.card = 7 := by decide
  obtain ⟨_, _, hν, hμ⟩ := fano_design.equality
  rw [hν, hμ, hc]
  decide

theorem fano_no_three_core :
    ¬ ∃ S ⊆ fanoPoints, S.card = 3 ∧
      ∀ H ∈ support fanoPoints (designNu fanoPoints 3 1), H ⊆ S ∨ H.card = 1 :=
  fano_design.no_three_core (by decide)

end
end ConstrainedZeta.Hidden.B5
