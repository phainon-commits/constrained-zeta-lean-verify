import Analysis.LowerRoot
import Analysis.A5Inverse

/-! Volume II A §2.4. Decreasing radial quantile with plateaus at atoms. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section

def radialQuantile (μ : Measure ℝ) (δ : ℝ) (d : ℕ) (r : ℝ) :=
  inverseLaw μ δ (1-r^d)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ B L r z : ℝ} {d : ℕ}

private theorem radial_input (hr : r ∈ Icc (0:ℝ) 1) (d : ℕ) :
    1-r^d ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2), sub_le_self _ (pow_nonneg hr.1 _)⟩

theorem radialQuantile_mem (hB : δ ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) (d : ℕ)
    (hr : r ∈ Icc (0:ℝ) 1) : radialQuantile μ δ d r ∈ Icc δ B :=
  (inv_spec hB hs (radial_input hr d)).1

theorem radialQuantile_plateau (hB : δ ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : 1-r^d ≤ μ.real (Iic δ)) :
    radialQuantile μ δ d r = δ :=
  le_antisymm ((inv_le_iff hB hs (radial_input hr d) le_rfl).mpr hp)
    (radialQuantile_mem hB hs d hr).1

theorem radialQuantile_one (hB : δ ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) (d : ℕ) :
    radialQuantile μ δ d 1 = δ := by
  apply radialQuantile_plateau hB hs (right_mem_Icc.mpr zero_le_one)
  rw [one_pow, sub_self]
  exact measureReal_nonneg

theorem radialQuantile_le_iff (hd : 0 < d) (hB : δ ≤ B)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) (hr : r ∈ Icc (0:ℝ) 1) (hz : δ ≤ z) :
    radialQuantile μ δ d r ≤ z ↔ tailRoot μ d z ≤ r := by
  rw [radialQuantile, inv_le_iff hB hs (radial_input hr d) hz,
    ← pow_le_pow_iff_left₀ (tailRoot_nonneg _ _ _) hr.1 hd.ne', tailRoot_pow μ hd,
    ← compl_Iic, measureReal_compl measurableSet_Iic]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
  constructor <;> intro h <;> linarith

theorem radialQuantile_antitone (hB : δ ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B) (d : ℕ) :
    AntitoneOn (radialQuantile μ δ d) (Icc 0 1) := by
  intro u hu v hv huv
  exact inverseLaw_mono hB hs (radial_input hv d) (radial_input hu d)
    (sub_le_sub_left (pow_le_pow_left₀ hu.1 huv d) 1)

/-- The open-tail inequality is sufficient even when the distribution has atoms.
The point just above the lower quantile is tested directly, with no derivative. -/
theorem radialQuantile_lip (hd : 0 < d) (hB : δ ≤ B) (hL : 0 < L)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc δ B)
    (hm : ∀ x y : ℝ, δ ≤ x → x < y → y ≤ B →
      tailRoot μ d y + (y-x)/L ≤ tailRoot μ d x) :
    LipschitzOnWith (NNReal.mk L hL.le) (radialQuantile μ δ d) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  change _ ≤ L * _
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, dist_comm u v]
    exact this v hv u hu (le_of_not_ge huv)
  rw [Real.dist_eq, Real.dist_eq,
     abs_of_nonneg (sub_nonneg.mpr (radialQuantile_antitone hB hs d hu hv huv)),
     abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  rcases huv.eq_or_lt with rfl | h
  · simp
  let x := radialQuantile μ δ d v
  let y := x + L * (v-u)
  have hx : δ ≤ x := (radialQuantile_mem hB hs d hv).1
  have hxy : x < y := lt_add_of_pos_right _ (mul_pos hL (sub_pos.mpr h))
  have hle : radialQuantile μ δ d u ≤ y := by
    by_cases hy : y ≤ B
    · have h₁ : tailRoot μ d x ≤ v := (radialQuantile_le_iff hd hB hs hv hx).mp le_rfl
      have h₂ := hm x y hx hxy hy
      have he : (y-x)/L = v-u := by
        rw [show y-x = L*(v-u) by unfold y; ring, mul_div_cancel_left₀ _ hL.ne']
      apply (radialQuantile_le_iff hd hB hs hu (hx.trans hxy.le)).mpr
      linarith
    · exact (radialQuantile_mem hB hs d hu).2.trans (le_of_not_ge hy)
  unfold y x at hle
  linarith

end
end ConstrainedZeta.Hidden.Endpoint
