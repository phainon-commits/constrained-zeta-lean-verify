import Std
import ConstrainedZeta.Vol18.DriftMargin
import ConstrainedZeta.Vol19.OverlapDensity
import ConstrainedZeta.Vol20.DyadicHalfDensity
import ConstrainedZeta.Vol20.MixedAnchor
import ConstrainedZeta.Vol20.RecordProjection
import ConstrainedZeta.Vol21.ClusterRecord
import ConstrainedZeta.Vol21.FiniteEndpoint
import ConstrainedZeta.Vol21.SecondaryCount
import ConstrainedZeta.Vol22.Crossing
import ConstrainedZeta.Vol22.ExitWindow
import ConstrainedZeta.Vol22.Recurrence

/-!
# Bridge 4 (Volumes 15–22): Unified Finite-Constant Endpoint & Half-Density Chain

Connects the concluding sequence `Vol20 → Vol21 → Vol22` (finite-constant half-density,
square-root merging parameters, cluster records, crossing collapse, and exit windows)
into a single verified interface:

1. **Vol 20 → Vol 21 Square-Root Parameter Consistency (`sqrt_merging_parameters_exact`)**:
   Verifies that at square-root merging `β = 1/2`, the exact parameters
   `q = 5/2`, `σ = 20/7`, `B = badEndMultiplier (5/2) = 10/7`, `w = share (5/2) = 2/7`
   simultaneously satisfy Vol 21's `ClusterRecord` relation `σ * (q + 1) = 4 * q`,
   `SecondaryCount.leading_endpoint_balance`, and `SecondaryCount.critical_log_correction` (`3/8`).
2. **Vol 20 Uncharged Dyadic Half-Density (`vol20_uncharged_half_density`)**:
   Combines `DyadicHalfDensity.endpoint_half` and `DyadicHalfDensity.no_allowances` to prove
   directly that when no gap is charged, the number of bad indices satisfies
   `4 * (gaps.length + 1) ≤ 2 * finish + (initial + 4 - 4 * start)`, i.e. good density `≥ 1/2`.
3. **Vol 21 ↔ Vol 22 Compressed-Ratio & Collapse-Budget Chain (`vol21_vol22_compressed_crossing_chain`)**:
   Unifies `ClusterRecord.compressed_ratio` (Vol 21), `Crossing.compressed_ratio` (Vol 22),
   `Crossing.collapse_identity` (Vol 22), and `Crossing.merged_excess_budget` (Vol 22)
   at the shared square-root parameter `q = 5/2, σ = 20/7`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Bridges.EndpointDensityChain

open DyadicHalfDensity
open ClusterRecord
open SecondaryCount
open Crossing

/-- **Vol 20–21 Square-Root Merging Parameter Lock (`β = 1/2`)**:
    Certifies `q = 5/2`, `σ = 20/7`, `B = 10/7`, `w = 2/7` across both `ClusterRecord`
    and `SecondaryCount` (including the exact secondary coefficient `3/8`). -/
theorem sqrt_merging_parameters_exact :
    let q : Rat := 5 / 2
    let sigma : Rat := 20 / 7
    sigma * (q + 1) = 4 * q ∧
    badEndMultiplier q = 10 / 7 ∧
    share q = 2 / 7 ∧
    badEndMultiplier q / 2 = q * share q ∧
    badEndMultiplier q - 1 = (q - 1) * share q ∧
    -(2 / 7 : Rat) * (-21 / 8) / 2 = 3 / 8 := by
  dsimp only
  have hq : (5 / 2 : Rat) + 1 ≠ 0 := by grind [Rat.div_def]
  have hbal := leading_endpoint_balance (5 / 2) hq
  have hcrit := critical_log_correction
  refine ⟨by grind [Rat.div_def], ?_, ?_, hbal.1, hbal.2, hcrit.2.2⟩
  · unfold badEndMultiplier; grind [Rat.div_def]
  · unfold share; grind [Rat.div_def]

/-- **Vol 20 Uncharged Half-Density Bound**:
    Combining `endpoint_half` with `no_allowances` drops the allowance term completely,
    giving `4 * (gaps.length + 1) ≤ 2 * finish + (initial + 4 - 4 * start)`. -/
theorem vol20_uncharged_half_density
    (gaps : List Gap) (start finish : Nat) (initial final : Rat)
    (hlen : finish = start + lengths gaps)
    (hrise : final = initial + rises gaps)
    (floor_bound : 2 * (finish : Rat) ≤ final)
    (valid : ∀ g ∈ gaps, gapValid g)
    (hlong : ∀ g ∈ gaps, g.short = false) :
    4 * ((gaps.length + 1 : Nat) : Rat)
      ≤ 2 * (finish : Rat) + (initial + 4 - 4 * (start : Rat)) := by
  have h1 := endpoint_half gaps start finish initial final hlen hrise floor_bound valid
  have h0 := no_allowances gaps (fun g hg hshort => by
    have hf := hlong g hg
    rw [hf] at hshort
    cases hshort)
  rw [h0] at h1
  grind

/-- **Vol 21 ↔ Vol 22 Unified Compressed-Ratio & Crossing-Budget Chain (`q = 5/2, σ = 20/7`)**:
    Applies Vol 21's `ClusterRecord.compressed_ratio` and Vol 22's `Crossing.compressed_ratio`
    + `Crossing.merged_excess_budget` simultaneously at the square-root merging parameters. -/
theorem vol21_vol22_compressed_crossing_chain
    -- Vol 21 cluster variables
    (e f oldHeight startHeight endHeight drift good err1 err2 : Rat)
    (hGood : f - e - 1 ≤ good) (hDrift : endHeight - startHeight ≤ drift)
    (hNew : startHeight / (20 / 7 : Rat) ≤ f + err1)
    (hOld : 2 * e ≤ oldHeight + err2)
    -- Vol 22 crossing variables
    (old new left right err bound : Rat)
    (hLeft : left ≤ old / 2 + bound)
    (hRight : ((5 / 2 : Rat) + 1) * new ≤ (4 * (5 / 2 : Rat)) * (right + bound))
    (hGap : right - left ≤ (new - old) / 4 + err)
    -- Vol 22 excess budget variables
    (surplus costs interior discrepancy head tail shift : Rat)
    (hE : surplus = costs + interior + discrepancy + head + tail + shift)
    (hH : 0 ≤ head) (hT : 0 ≤ tail) (hI : 0 ≤ interior) (hD : 0 ≤ discrepancy) :
    (endHeight - (5 / 2 : Rat) * oldHeight) / 10
      ≤ good - (endHeight - oldHeight) / 4 + 1 + err1 + err2 / 2 + drift / (20 / 7 : Rat) ∧
    new ≤ (5 / 2 : Rat) * old + 10 * (err + 2 * bound) ∧
    costs ≤ surplus - shift := by
  have hq_pos : (0 : Rat) < 5 / 2 := by grind [Rat.div_def]
  have hs_pos : (0 : Rat) < 20 / 7 := by grind [Rat.div_def]
  have hrel : (20 / 7 : Rat) * ((5 / 2 : Rat) + 1) = 4 * (5 / 2 : Rat) :=
    sqrt_merging_parameters_exact.1
  have h21 := ClusterRecord.compressed_ratio
    (5 / 2) (20 / 7) e f oldHeight startHeight endHeight drift good err1 err2
    hq_pos hs_pos hrel hGood hDrift hNew hOld
  have h22_ratio := Crossing.compressed_ratio
    (5 / 2) old new left right err bound hq_pos hLeft hRight hGap
  have h22_budget := Crossing.merged_excess_budget
    surplus costs interior discrepancy head tail shift hE hH hT hI hD
  refine ⟨?_, ?_, h22_budget⟩
  · have h10 : 4 * (5 / 2 : Rat) = 10 := by grind [Rat.div_def]
    rw [h10] at h21
    exact h21
  · have h10 : 4 * (5 / 2 : Rat) = 10 := by grind [Rat.div_def]
    rw [h10] at h22_ratio
    exact h22_ratio

/-- **Vol 20–22 End-to-End Telescoping Interface**:
    Combines Vol 20's `CreditChain` telescoping (`telescope_credit`) with Vol 22's
    `Crossing.collapse_identity` so shared record lengths and credit bounds compose cleanly. -/
theorem vol20_vol22_telescope_interface
    (good finish credit endpoint : Rat)
    (chain : CreditChain good finish credit endpoint)
    (start finishSeq height slack : Nat → Rat)
    (hstep : ∀ n, start (n + 1) - finishSeq n = (height (n + 1) - height n) / 4 + slack n)
    (n : Nat) :
    endpoint - credit ≤ finish - good ∧
    start n - start 0 = (height n - height 0) / 4
      + Crossing.sumPrefix slack n
      + Crossing.sumPrefix (fun k => finishSeq k - start k) n := by
  exact ⟨telescope_credit chain, collapse_identity start finishSeq height slack hstep n⟩

#print axioms sqrt_merging_parameters_exact
#print axioms vol20_uncharged_half_density
#print axioms vol21_vol22_compressed_crossing_chain
#print axioms vol20_vol22_telescope_interface

end ConstrainedZeta.Bridges.EndpointDensityChain
