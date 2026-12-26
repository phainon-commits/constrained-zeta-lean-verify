import Analysis.B4UpperGrid
import Analysis.B4UpperParameters

/-! The universal continuous upper bound in Volume 2B, B4. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open scoped BigOperators

/-- For a pointwise mean of at least h/2 and 1-Lipschitz violations bounded
by h, the number needed for strict exclusion is at most
d log(1/h) / log 2 plus a dimension-dependent multiple of log log(1/h). -/
theorem b4_universal_upper {d : ℕ} (_hd : 0 < d) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (h : ℝ), 0 < h → h < δ → ∀ (U : Labels) (V : ℕ → Point d → ℝ),
    U.Nonempty →
    (∀ i ∈ U, LipschitzOnWith 1 (V i) (cube d)) →
    (∀ i ∈ U, ∀ x ∈ cube d, 0 ≤ V i x ∧ V i x ≤ h) →
    (∀ x ∈ cube d, h / 2 * (U.card : ℝ) ≤ ∑ i ∈ U, V i x) →
    ∃ S ⊆ U, Excludes d V S ∧
      (S.card : ℝ) ≤ (d : ℝ) * Real.log (1/h) / Real.log 2 +
        C * Real.log (Real.log (1/h)) := by
  obtain ⟨C,δ,hC,hδ,hp⟩ := b4_upper_parameters d
  refine ⟨C,δ,hC,hδ,fun h hh hδ' U V hu hl hb hav => ?_⟩
  obtain ⟨q,n,hq,hη,hm,hpow,hn⟩ := hp h hh hδ'
  obtain ⟨S,hSU,hSn,he⟩ := b4_upper_grid hq hh hη hm hpow hu hl
    (fun i hi x hx => (hb i hi x hx).2) hav
  have hSn' : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  exact ⟨S,hSU,he,hSn'.trans hn⟩

end ConstrainedZeta.Hidden
