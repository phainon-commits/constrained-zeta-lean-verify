import Analysis.SlabCube

/-! Endpoint tail bounds for a Lipschitz function on the unit cube. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open MeasureTheory

theorem ae_cube (d : ℕ) : ∀ᵐ x ∂uniformCube d, x ∈ cube d := by
  rw [uniformCube_eq_volume_restrict]
  apply ae_restrict_mem
  rw [cube, Set.pi_univ_Icc]
  exact measurableSet_Icc

/-- A closed sup-metric ball about `x` contains a box of side `r` inside the cube. -/
private theorem box_volume_le {d : ℕ} {x : Point d} (hx : x ∈ cube d)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) {s : Set (Point d)}
    (hs : ∀ y ∈ cube d, dist y x ≤ r → y ∈ s) :
    r ^ d ≤ (uniformCube d).real s := by
  let a : Point d := fun i => min (x i) (1 - r)
  let b : Point d := fun i => a i + r
  have hab : a ≤ b := fun i => le_add_of_nonneg_right hr
  have ha₀ (i : Fin d) : 0 ≤ a i :=
    le_min (cube_eval_mem_Icc hx i).1 (sub_nonneg.mpr hr₁)
  have hb₁ (i : Fin d) : b i ≤ 1 := by
    have hai : a i ≤ 1 - r := min_le_right _ _
    change a i + r ≤ 1
    linarith
  have hax (i : Fin d) : a i ≤ x i := min_le_left _ _
  have hxb (i : Fin d) : x i ≤ b i := by
    have hxi : x i ≤ 1 := (cube_eval_mem_Icc hx i).2
    change x i ≤ min (x i) (1 - r) + r
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_self _ hr) (sub_le_sub_right hxi _)
  have hbox : Set.Icc a b ⊆ cube d := by
    intro y hy
    exact Set.mem_pi.mpr fun i _ => ⟨(ha₀ i).trans (hy.1 i), (hy.2 i).trans (hb₁ i)⟩
  have hdist (y : Point d) (hy : y ∈ Set.Icc a b) : dist y x ≤ r := by
    apply (dist_pi_le_iff hr).mpr
    intro i
    rw [Real.dist_eq, abs_le]
    have hay : a i ≤ y i := hy.1 i
    have hyb : y i ≤ a i + r := hy.2 i
    have hxi : x i ≤ a i + r := hxb i
    constructor <;> linarith [hax i]
  have hvol : (uniformCube d).real (Set.Icc a b) = r ^ d := by
    rw [Measure.real, uniformCube_eq_volume_restrict, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hbox, Real.volume_Icc_pi_toReal hab]
    simp [b]
  rw [← hvol]
  exact measureReal_mono fun y hy => hs y (hbox hy) (hdist y hy)

private theorem tail_of_dist {d : ℕ} {L : NNReal} {f : Point d → ℝ} {x : Point d}
    (hL : 0 < L) (hf : LipschitzOnWith L f (cube d)) (hx : x ∈ cube d)
    {t : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) {s : Set (Point d)}
    (hs : ∀ y, dist (f y) (f x) ≤ t → y ∈ s) :
    (t / (L : ℝ)) ^ d ≤ (uniformCube d).real s := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  apply box_volume_le hx (div_nonneg ht hL'.le) ((div_le_one hL').mpr htL)
  intro y hy hdist
  apply hs
  calc
    dist (f y) (f x) ≤ (L : ℝ) * dist y x := hf.dist_le_mul y hy x hx
    _ ≤ (L : ℝ) * (t / L) := mul_le_mul_of_nonneg_left hdist hL'.le
    _ = t := by rw [mul_comm, div_mul_cancel₀ _ hL'.ne']

/-- An attained value of zero gives a lower bound for the lower tail. -/
theorem lower_tail {d : ℕ} {L : NNReal} {f : Point d → ℝ} {x : Point d}
    (hL : 0 < L) (hf : LipschitzOnWith L f (cube d)) (hx : x ∈ cube d) (hx0 : f x = 0)
    {t : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    (t / (L : ℝ)) ^ d ≤ (uniformCube d).real {y | f y ≤ t} := by
  apply tail_of_dist hL hf hx ht htL
  intro y hy
  rw [Real.dist_eq, hx0, sub_zero] at hy
  exact (le_abs_self (f y)).trans hy

/-- An attained value `B` gives a lower bound for the upper tail. -/
theorem upper_tail {d : ℕ} {L : NNReal} {f : Point d → ℝ} {x : Point d}
    (hL : 0 < L) (hf : LipschitzOnWith L f (cube d)) (hx : x ∈ cube d)
    {B : ℝ} (hxB : f x = B) {t : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    (t / (L : ℝ)) ^ d ≤ (uniformCube d).real {y | B - t ≤ f y} := by
  apply tail_of_dist hL hf hx ht htL
  intro y hy
  rw [Real.dist_eq, hxB] at hy
  change B - t ≤ f y
  linarith [(abs_le.mp hy).1]

end ConstrainedZeta.Hidden.Endpoint
