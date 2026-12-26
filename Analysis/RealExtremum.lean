import ConstrainedZeta.Vol03.MomentGapAndIdentifiability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Volume 3D §10.1: the real extremum of the two-moment quotient

The scalar quotient in the manuscript has a unique maximum on `[0, 1]`.
Its maximizer is the unique real root of the cubic. The quotient value and its
bounds follow from the exact remainder identity and strict rational endpoint signs.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol03.RealExtremum

open Set


noncomputable section

/-- Cubic determining the maximizing parameter in the manuscript. -/
def r2Cubic (a : ℝ) : ℝ :=
  1 - 2 * a + a * a - (a * a * a) / 3

def r2Numerator (a : ℝ) : ℝ :=
  a - 3 * (a * a) / 2 + 2 * (a * a * a) / 3

def r2Denominator (a : ℝ) : ℝ :=
  1 - a + (a * a) / 2

def r2Quotient (a : ℝ) : ℝ :=
  r2Numerator a / r2Denominator a

theorem cast_r2Cubic (a : ℚ) :
    (MomentGapAndIdentifiability.r2Cubic a : ℝ) = r2Cubic (a : ℝ) := by
  simp [MomentGapAndIdentifiability.r2Cubic, r2Cubic]

theorem cast_r2Numerator (a : ℚ) :
    (MomentGapAndIdentifiability.r2Numerator a : ℝ) = r2Numerator (a : ℝ) := by
  simp [MomentGapAndIdentifiability.r2Numerator, r2Numerator]

theorem cast_r2Denominator (a : ℚ) :
    (MomentGapAndIdentifiability.r2Denominator a : ℝ) = r2Denominator (a : ℝ) := by
  simp [MomentGapAndIdentifiability.r2Denominator, r2Denominator]

theorem r2_all_remainder_identity (a : ℝ) :
    r2Numerator a - (2 * a - 1) * r2Denominator a = r2Cubic a := by
  unfold r2Numerator r2Denominator r2Cubic
  ring

theorem r2_all_denominator_pos (a : ℝ) : 0 < r2Denominator a := by
  unfold r2Denominator
  nlinarith [sq_nonneg (a - 1)]

theorem r2_cubic_strictAnti : StrictAnti r2Cubic := by
  intro a b hab
  have hfactor : 0 < 3 + (1 - a)^2 + (1 - a) * (1 - b) + (1 - b)^2 := by
    nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg ((1 - a) + (1 - b))]
  have hdiff : 3 * (r2Cubic a - r2Cubic b) =
      (b - a) * (3 + (1 - a)^2 + (1 - a) * (1 - b) + (1 - b)^2) := by
    unfold r2Cubic
    ring
  have hpos := mul_pos (sub_pos.mpr hab) hfactor
  rw [← hdiff] at hpos
  linarith

theorem r2_all_real_root_bracket :
    0 < r2Cubic (677814 / 1000000) ∧ r2Cubic (677815 / 1000000) < 0 := by
  obtain ⟨hleft, hright⟩ := MomentGapAndIdentifiability.r2_all_root_bracket
  constructor
  · have h : (0 : ℝ) < (MomentGapAndIdentifiability.r2Cubic (677814 / 1000000) : ℝ) :=
      Rat.cast_pos.mpr hleft
    simpa [cast_r2Cubic] using h
  · have h : (MomentGapAndIdentifiability.r2Cubic (677815 / 1000000) : ℝ) < 0 :=
      Rat.cast_lt_zero.mpr hright
    simpa [cast_r2Cubic] using h

theorem r2_all_real_root :
    ∃ r : ℝ, r2Cubic r = 0 ∧ 677814 / 1000000 < r ∧ r < 677815 / 1000000 := by
  have hcontinuous : Continuous r2Cubic := by
    unfold r2Cubic
    fun_prop
  have ⟨hleft, hright⟩ := r2_all_real_root_bracket
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc'
    (show (677814 / 1000000 : ℝ) ≤ 677815 / 1000000 by norm_num)
    hcontinuous.continuousOn (show 0 ∈ Icc (r2Cubic (677815 / 1000000))
      (r2Cubic (677814 / 1000000)) from ⟨hright.le, hleft.le⟩)
  refine ⟨r, hroot, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
  · intro h
    rw [h, hroot] at hleft
    exact (lt_irrefl (0 : ℝ)) hleft
  · intro h
    rw [← h, hroot] at hright
    exact (lt_irrefl (0 : ℝ)) hright

theorem r2_all_unique_real_root : ∃! r : ℝ, r2Cubic r = 0 := by
  obtain ⟨r, hroot, _, _⟩ := r2_all_real_root
  exact ⟨r, hroot, fun _ hs => r2_cubic_strictAnti.injective (hs.trans hroot.symm)⟩

theorem r2_all_quotient_eq_two_a_sub_one (r : ℝ) (hroot : r2Cubic r = 0) :
    r2Quotient r = 2 * r - 1 := by
  apply (div_eq_iff (r2_all_denominator_pos r).ne').mpr
  exact sub_eq_zero.mp ((r2_all_remainder_identity r).trans hroot)

private theorem gap_factor (r a : ℝ) (hroot : r2Cubic r = 0) :
    (2 * r - 1) * r2Denominator a - r2Numerator a =
      (a - r)^2 * (1 - r / 3 - 2 * a / 3) := by
  calc
    _ = (a - r)^2 * (1 - r / 3 - 2 * a / 3) - r2Cubic r := by
      unfold r2Numerator r2Denominator r2Cubic
      ring
    _ = _ := by rw [hroot, sub_zero]

/-- Every parameter in `[0, 1]` distinct from the root has a strictly smaller quotient. -/
theorem r2_all_quotient_lt_at_other (r a : ℝ) (hroot : r2Cubic r = 0)
    (hr : r < 1) (ha : a ∈ Icc (0 : ℝ) 1) (hne : a ≠ r) :
    r2Quotient a < r2Quotient r := by
  rw [r2_all_quotient_eq_two_a_sub_one r hroot]
  unfold r2Quotient
  apply (div_lt_iff₀ (r2_all_denominator_pos a)).mpr
  have hfactor : 0 < 1 - r / 3 - 2 * a / 3 := by linarith [ha.2]
  have hgap := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hfactor
  rw [← gap_factor r a hroot] at hgap
  exact sub_pos.mp hgap

/-- The actual cubic root uniquely maximizes the quotient on `[0, 1]`. Its
quotient value equals `2r - 1` and lies in `(0.355628, 0.355630)`. -/
theorem r2_all_real_extremum :
    ∃ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧
      r2Cubic r = 0 ∧
      (∀ s : ℝ, r2Cubic s = 0 → s = r) ∧
      677814 / 1000000 < r ∧ r < 677815 / 1000000 ∧
      r2Quotient r = 2 * r - 1 ∧
      355628 / 1000000 < 2 * r - 1 ∧ 2 * r - 1 < 355630 / 1000000 ∧
      (∀ a ∈ Icc (0 : ℝ) 1, r2Quotient a ≤ r2Quotient r) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, r2Quotient a = r2Quotient r ↔ a = r) := by
  obtain ⟨r, hroot, hleft, hright⟩ := r2_all_real_root
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨r, hr, hroot, fun _ hs => r2_cubic_strictAnti.injective (hs.trans hroot.symm),
    hleft, hright, r2_all_quotient_eq_two_a_sub_one r hroot, by linarith, by linarith, ?_, ?_⟩
  · intro a ha
    by_cases h : a = r
    · rw [h]
    · exact (r2_all_quotient_lt_at_other r a hroot hr.2 ha h).le
  · intro a ha
    constructor
    · intro heq
      by_contra hne
      exact (r2_all_quotient_lt_at_other r a hroot hr.2 ha hne).ne heq
    · rintro rfl
      rfl

end

#print axioms cast_r2Cubic
#print axioms cast_r2Numerator
#print axioms cast_r2Denominator
#print axioms r2_all_remainder_identity
#print axioms r2_all_denominator_pos
#print axioms r2_all_unique_real_root
#print axioms r2_all_quotient_eq_two_a_sub_one
#print axioms r2_all_quotient_lt_at_other
#print axioms r2_all_real_extremum

end ConstrainedZeta.Vol03.RealExtremum
