import Analysis.A6Cover
import Analysis.A7Equality
import Analysis.A7Trigger
import Analysis.EndpointFinite

/-! Finite certificates triggered directly by the two derivative orders or by A4. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory
noncomputable section

def budget (A L d γ τ : ℝ) :=
  (3+2*(d+1)*Real.log 2) * (A*L^d)^(1/(d+1)) * (γ-τ)^(-d/(d+1))

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : Measure Ω} [IsProbabilityMeasure π]
  {c b d τ γ : ℝ} {L : NNReal}

theorem BallMass.two_orders (h : BallMass μ c d) (hc : 0 < c) (hd : 0 < d)
    (hL : 1 ≤ (L:ℝ)) {w : Ω → X → ℝ}
    (hw : Measurable (Function.uncurry w)) (hb : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ a x, b * (1 - w a x) ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ a, LipschitzWith L (fun x => b * (1 - w a x))) (hτ : 0 ≤ τ) (hγ : τ < γ)
    (ht : γ ≤ b * (1 - averagedJet μ π w 1) -
      ((d+1)*(d+2)*(L:ℝ)^d*(b^2 * (averagedJet μ π w 2 - (averagedJet μ π w 1)^2))/
        (2*c))^(1/(d+2))) :
    ∃ S : Finset Ω, (S.card:ℝ) ≤ budget (2^d/c) L d γ τ ∧
        ∀ x, ∃ a ∈ S, τ < b * (1 - w a x) :=
  (h.packingBound hc).A6 (h.packingConstant_one_le hc hd) hd hL hl
    (fun a x => (hu a x).2) hτ hγ (π := π)
    (fun x => ht.trans (h.jet_lower_bound hc hd hL π hw hb hu hl x))

theorem cube_packing (m : ℕ) :
    PackingBound (UnitCube m) ((2:ℝ)^(m:ℝ)/1) m := by
  have hm : BallMass (cubeLaw m) 1 (m:ℝ) := by
    intro x r hr hr1
    simpa using cube_ball x hr hr1
  exact hm.packingBound zero_lt_one

theorem A4_finite {m r : ℕ} {δ a : ℝ} {f : Point m → ℝ} {v : Ω → UnitCube m → ℝ}
    (hd : 0 < m) (hL : 1 ≤ (L:ℝ)) (h : Admissible L f)
    (hu : ∀ i x, v i x ≤ 1) (hl : ∀ i, LipschitzWith L (v i))
    (he : ∀ x : UnitCube m, f x = averageViolation π v x)
    (hδ : 0 < δ) (h1 : δ < 1) (hJ : 1 < J (2*r+1) m L δ)
    (hpsd : hankelPSD (uniformCube m) f r a) (hτ : 0 ≤ τ) (ha : τ < a - δ) :
    ∃ S : Finset Ω, (S.card:ℝ) ≤ budget ((2:ℝ)^(m:ℝ)/1) L m (a-δ) τ ∧
      ∀ x, ∃ i ∈ S, τ < v i x := by
  have hm : BallMass (cubeLaw m) 1 (m:ℝ) := by
    intro x t ht ht1
    simpa using cube_ball x ht ht1
  have hd' : 0 < (m : ℝ) := by exact_mod_cast hd
  apply (cube_packing m).A6 (hm.packingConstant_one_le zero_lt_one hd') hd' hL hl hu hτ ha
    (π := π)
  intro x
  obtain ⟨_,_,_,hmin⟩ := h.attained
  rw [← he]
  have hq := (hankelPSD_iff_le_rayleigh h.law).mp hpsd
  exact (sub_le_sub hq le_rfl).trans ((h.A4 hδ h1 (h1.le.trans hL) hJ).le.trans
    (hmin _ x.property))

end
end ConstrainedZeta.Hidden.Endpoint
