import Analysis.EndpointIntegral

/-! Volume II A §2.2. Rescaling and the finite upper estimate. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Polynomial
noncomputable section

/-- Pull back the polynomial test, including polynomials with null denominator. -/
theorem UnitLaw.rayleigh_rescale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {v t δ : ℝ} {r : ℕ}
    (hf : UnitLaw μ f) (hg : UnitLaw μ (fun x => (f x - v)/t))
    (ht : 0 < t) (hr : v + t*δ ≤ rayleigh μ f r) :
    δ ≤ rayleigh μ (fun x => (f x - v)/t) r := by
  apply hg.le_rayleigh_iff.mpr
  intro P hp
  let Q := P.comp ((X - C v) * C t⁻¹)
  have hd : Q.natDegree ≤ r := by
    have hd1 : (X - C v).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    have hd2 : ((X - C v) * C t⁻¹).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      rw [natDegree_C, Nat.add_zero]
      exact hd1
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hp hd2).trans (Nat.mul_one _).le)
  have he (x : Ω) : P.eval ((f x - v)/t) = Q.eval (f x) := by
    unfold Q
    rw [eval_comp, eval_mul, eval_sub, eval_X, eval_C, eval_C, div_eq_mul_inv]
  have hw := hf.le_rayleigh_iff.mp hr Q hd
  have hi : t * numer μ (fun x => (f x - v)/t) P = numer μ f Q - v * denom μ f Q := by
    rw [numer, numer, denom, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hf.integrable_num Q) ((hf.integrable_sq Q).const_mul v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [he]
    field_simp
  have he' : denom μ (fun x => (f x - v)/t) P = denom μ f Q := by
    simp only [denom, he]
  rw [he']
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [hi]
  linarith

variable {d m s : ℕ} {M : NNReal} {f : Point d → ℝ} {t L δ a : ℝ}

/-- The translated and rescaled cube stays in the unit range in both scaling regimes. -/
theorem Admissible.upper_rescale (h : Admissible M f)
    (ht : 0 < t) (htM : 1 ≤ t ∨ (M:ℝ) ≤ t) (hML : (M:ℝ) = t*L) (hL : 1 ≤ L) :
    Admissible (NNReal.mk L (zero_le_one.trans hL)) (fun x => (f x - minimum f)/t) := by
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hw := h.shift.lip.dist_le_mul x hx y hy
    simp only [Real.dist_eq, hML] at hw
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    change _ ≤ L * dist x y * t
    linarith
  · intro x hx
    have hh := h.shift.unit x hx
    refine ⟨div_nonneg hh.1 ht.le, (div_le_one ht).mpr ?_⟩
    rcases htM with h1 | h2
    · exact hh.2.trans h1
    · obtain ⟨z, hz, hz0, _⟩ := h.attained
      have hz' : minimum (fun y => f y - minimum f) = 0 := by
        obtain ⟨_, _, _, hm⟩ := h.shift.attained
        exact le_antisymm ((hm z hz).trans_eq (sub_eq_zero.mpr hz0)) h.shift.minimum_mem.1
      exact (h.shift.amplitude_le hz' hx rfl).trans h2

/-- At small amplitude the artificial endpoint 1/2 suffices. Above it the
attained maximum supplies the extra upper-tail loss. -/
theorem Admissible.upper_cube (h : Admissible M f)
    (ht : 0 < t) (htM : 1 ≤ t ∨ (M:ℝ) ≤ t) (hML : (M:ℝ) = t*L) (hL : 1 ≤ L)
    (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ < 1/2) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hr : minimum f + t*δ ≤ rayleigh (uniformCube d) f (m+s)) :
    ∃ B ∈ Set.Icc (1/2:ℝ) 1, (B = 1/2 ∨ B ≤ 1/t) ∧
      model (2*m+1) (2*s) d L δ B ≤
        if B = 1/2 then 1 else 1 - ((B-a)/L)^d + Real.exp (-((2*s:ℕ):ℝ)*a/B) := by
  let g := fun x => (f x - minimum f)/t
  let K := NNReal.mk L (zero_le_one.trans hL)
  have hk : 0 < L := zero_lt_one.trans_le hL
  have hK : 0 < K := NNReal.coe_pos.mp hk
  have hg : Admissible K g := h.upper_rescale ht htM hML hL
  have hc : IsCompact (cube d) := by
    rw [cube, Set.pi_univ_Icc]
    exact isCompact_Icc
  obtain ⟨x,hx,hxmax⟩ := hc.exists_isMaxOn (cube_nonempty d) hg.lip.continuousOn
  let B := max (1/2:ℝ) (g x)
  have hB : 1/2 ≤ B := le_max_left _ _
  have hB1 : B ≤ 1 := max_le (by norm_num) (hg.unit x hx).2
  have hmax : ∀ y ∈ cube d, g y ≤ B := fun _ hy => le_trans (hxmax hy) (le_max_right _ _)
  have hb : δ < B := hδ'.trans_le hB
  have hB0 := hδ.trans hb
  have hxB (hne : B ≠ 1/2) : g x = B := by
    exact (max_eq_right (le_of_not_ge (fun he => hne (max_eq_left he)))).symm
  refine ⟨B, ⟨hB,hB1⟩, ?_, ?_⟩
  · by_cases he : B = 1/2
    · exact Or.inl he
    · right
      rw [← hxB he]
      exact div_le_div_of_nonneg_right (h.shift.unit x hx).2 ht.le
  obtain ⟨z,hz,hz0,_⟩ := h.attained
  have hgz : g z = 0 := by simp [g, hz0]
  have hi := model_le_integral hg.law (Nat.succ_pos (2*m)) hd hk hδ hb ((ae_cube d).mono hmax)
    (fun _ hv hw => lower_tail hK hg.lip hz hgz hv (hw.trans ((hb.le.trans hB1).trans hL))) (2*s)
  have hrg : 0 + δ ≤ rayleigh (uniformCube d) g (m+s) := by
    rw [zero_add]
    exact h.law.rayleigh_rescale hg.law ht hr
  have he := hg.law.endpoint_test hδ hb hrg
  simp only [sub_zero] at he
  refine hi.trans (he.trans ?_)
  split
  · have hint := hg.law.integrable_cutoff 0 B (2*s)
    simp only [sub_zero] at hint
    calc
      _ ≤ ∫ _ : Point d, (1:ℝ) ∂uniformCube d := by
        apply integral_mono_ae hint (integrable_const _)
        filter_upwards [ae_cube d] with y hy
        exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one hB0).mpr (hmax y hy)))
          (sub_le_self _ (div_nonneg (hg.unit y hy).1 hB0.le))
      _ = 1 := by simp
  · rename_i hne
    exact hg.cutoff_integral_le hK hx (hxB hne) hmax hB0 ha (ha'.trans hB)
      ((sub_le_self _ ha).trans (hB1.trans hL)) (2*s)

end
end ConstrainedZeta.Hidden.Endpoint

