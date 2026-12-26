import Analysis.EndpointHankel

/-! Volume II A §2. The cube class uses only values on the closed cube. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

variable {d : ℕ} {L : NNReal} {f : Point d → ℝ}

structure Admissible (L : NNReal) (f : Point d → ℝ) : Prop where
  lip : LipschitzOnWith L f (cube d)
  unit : ∀ x ∈ cube d, f x ∈ Set.Icc (0 : ℝ) 1

theorem Admissible.law (h : Admissible L f) : UnitLaw (uniformCube d) f := by
  refine ⟨?_, (ae_cube d).mono h.unit⟩
  rw [uniformCube_eq_volume_restrict]
  apply h.lip.continuousOn.aestronglyMeasurable
  rw [cube, Set.pi_univ_Icc]
  exact measurableSet_Icc

theorem cube_nonempty (d : ℕ) : (cube d).Nonempty :=
  ⟨0, Set.mem_pi.mpr fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

def minimum (f : Point d → ℝ) := sInf (f '' cube d)

theorem Admissible.attained (h : Admissible L f) :
    ∃ x ∈ cube d, f x = minimum f ∧ ∀ y ∈ cube d, minimum f ≤ f y := by
  have hc : IsCompact (cube d) := by
    rw [cube, Set.pi_univ_Icc]
    exact isCompact_Icc
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn (cube_nonempty d) h.lip.continuousOn
  have hmin : IsLeast (f '' cube d) (f x) := ⟨⟨x,hx,rfl⟩, by
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy⟩
  exact ⟨x,hx,hmin.csInf_eq.symm, fun y hy => le_trans (le_of_eq hmin.csInf_eq) (hm hy)⟩

theorem Admissible.minimum_mem (h : Admissible L f) : minimum f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x,hx,he,_⟩ := h.attained
  exact he ▸ h.unit x hx

theorem Admissible.minimum_le (h : Admissible L f) (r : ℕ) :
    minimum f ≤ rayleigh (uniformCube d) f r := by
  obtain ⟨_,_,_,hm⟩ := h.attained
  exact h.law.lower ((ae_cube d).mono hm) r

theorem Admissible.shift (h : Admissible L f) :
    Admissible L (fun x => f x - minimum f) := by
  obtain ⟨_,_,_,hm⟩ := h.attained
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_sub_right]
    exact h.lip.dist_le_mul x hx y hy
  · exact fun x hx => ⟨sub_nonneg.mpr (hm x hx),
      (sub_le_self _ h.minimum_mem.1).trans (h.unit x hx).2⟩

theorem Admissible.shift_tail (h : Admissible L f) (hL : 0 < L)
    {t : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    (t / (L : ℝ))^d ≤ (uniformCube d).real {x | f x - minimum f ≤ t} := by
  obtain ⟨x,hx,he,_⟩ := h.attained
  exact lower_tail hL h.shift.lip hx (sub_eq_zero.mpr he) ht htL

def widths (d : ℕ) (L : NNReal) (r : ℕ) : Set ℝ :=
  {v | ∃ f : Point d → ℝ, Admissible L f ∧ rayleigh (uniformCube d) f r - minimum f = v}

def width (d : ℕ) (L : NNReal) (r : ℕ) := sSup (widths d L r)

def gaps (d : ℕ) (L : NNReal) (k : ℕ) : Set ℝ :=
  {v | ∃ f g : Point d → ℝ, Admissible L f ∧ Admissible L g ∧ minimum f = 0 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → moment (uniformCube d) f j = moment (uniformCube d) g j) ∧
    minimum g = v}

def delta (d : ℕ) (L : NNReal) (k : ℕ) := sSup (gaps d L k)

theorem zero_admissible (d : ℕ) (L : NNReal) : Admissible L (fun _ : Point d => (0 : ℝ)) := by
  refine ⟨LipschitzOnWith.of_dist_le_mul ?_, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  intro x _ y _
  rw [dist_self]
  exact mul_nonneg (by positivity) dist_nonneg

theorem zero_gap (d : ℕ) (L : NNReal) (k : ℕ) : 0 ∈ gaps d L k := by
  have h := zero_admissible d L
  obtain ⟨_,_,he,_⟩ := h.attained
  exact ⟨_,_,h,h,he.symm, fun _ _ _ => rfl,he.symm⟩

theorem widths_bdd (d : ℕ) (L : NNReal) (r : ℕ) : BddAbove (widths d L r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f,h,rfl⟩
  exact (sub_le_self _ h.minimum_mem.1).trans (h.law.upper r)

theorem delta_odd_le_width (d : ℕ) (L : NNReal) (r : ℕ) :
    delta d L (2*r+1) ≤ width d L r := by
  apply csSup_le ⟨_, zero_gap d L _⟩
  rintro _ ⟨f,g,hf,hg,h0,hmatch,rfl⟩
  have hw : rayleigh (uniformCube d) f r - minimum f ≤ width d L r :=
    le_csSup (widths_bdd d L r) ⟨f,hf,rfl⟩
  rw [h0, sub_zero, rayleigh_congr hf.law hg.law hmatch] at hw
  exact (hg.minimum_le r).trans hw

end
end ConstrainedZeta.Hidden.Endpoint
