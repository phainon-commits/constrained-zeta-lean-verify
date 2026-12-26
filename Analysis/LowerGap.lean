import Analysis.LowerRealize
import Analysis.LowerCutoff
import Analysis.LowerCases

/-! Volume II A §2.4. Finite feasibility via two radial laws and the cone cut.
No asymptotic assumptions are needed for the finite construction. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set Filter
noncomputable section

variable {k d p : ℕ} {L δ a B η R t H ε : ℝ} {M : NNReal}

theorem lower_gap_finite (hd : 0 < d) (hk : 0 < k) (hL : 0 < L)
    (hδ : 0 < δ) (ha : δ < a) (hB : a < B) (hBL : B ≤ L)
    (hη : 0 ≤ η) (he : η^d = 2*((k:ℝ)+1)*δ*model k 0 d L δ B/a)
    (hR : d*δ/L < R) (hm : R = 1 - model k 0 d L δ B - fillMass d L δ a B η)
    (ht : 0 < t) (hM : (M:ℝ) = t*L) (hu : t*B ≤ 1) :
    t*δ ∈ gaps d M k := by
  have hδB := ha.trans hB
  have hδL := hδB.le.trans hBL
  have hR0 : 0 ≤ R := le_trans (by positivity) hR.le
  have hρ : 0 ≤ (δ/L)^d := by positivity
  have htails := lowerLaw_tails hk hL hδ.le hδB ha d
  rw [← he] at htails
  obtain ⟨g,hgl,hgr,hg0,_,hgm⟩ := realize_joined hd hL ha.le hB.le hη hR0 hR.le
    (plusLaw_support hk hδB d L) htails.1 (by rw [plusLaw_mass hk hδ.le hδB hL]; linarith)
  obtain ⟨f,hfl,hfr,_,hfp,hfm⟩ := realize_joined hd hL ha.le hB.le hη (add_nonneg hR0 hρ)
    (hR.le.trans (le_add_of_nonneg_right hρ)) (minusLaw_support hk hδB d L) htails.2
    (by rw [minusLaw_mass hk hd hL hδ hδB]; linarith)
  have hf : ∀ x ∈ cube d, δ ≤ f x := fun x hx => (hfr x hx).1
  have hc := cutCone_map hd hL hδ hδL hfl hf hfp
  rw [hfm] at hc
  have hcm := joinedLaw_replace hR0 hρ hc
  refine realize_gap hL ht hM hu hδ.le (cutCone_lip hL hfl) hgl
    (fun x hx => ⟨cutCone_nonneg hL hδ hf hx, (min_le_left _ _).trans (hfr x hx).2⟩)
    hgr (cutCone_zero hL hδ hf) hg0 ?_
  intro i hi
  rw [hgm,hcm]
  exact joinedLaw_moments hk hδ.le ha.le hB.le hδB hL d η R i hi

theorem LowerCase.gap {v b t : ℕ → ℝ} {m : ℕ → NNReal}
    (hc : LowerCase d p L H ε v b) (hd : 0 < d) (hL : 0 < L)
    (hs : ∀ᶠ k in atTop, 0 < t k ∧ (m k:ℝ) = t k * L ∧ t k * b k ≤ 1) :
    ∀ᶠ k in atTop, t k * lowerGap v k ∈ gaps d (m k) k := by
  filter_upwards [eventually_gt_atTop 0,hc.interval,hc.mass_mem,hc.reserve_gt,hs]
    with k hk hi hj hr ht
  have he := lowerEta_spec hd v hj.1
  exact lower_gap_finite hd hk hL hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 he.1 he.2 hr rfl
    ht.1 ht.2.1 ht.2.2

end
end ConstrainedZeta.Hidden.Endpoint
