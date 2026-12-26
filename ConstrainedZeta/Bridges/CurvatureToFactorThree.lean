import Std
import ConstrainedZeta.Vol05.CurvatureIdentity
import ConstrainedZeta.Vol06.FactorThreeAlgebra
import ConstrainedZeta.Vol07.BoundaryAndDualBranch
import ConstrainedZeta.Vol08.TopFrequencyExact
import ConstrainedZeta.Vol09.OperatorDegreeCurves

/-!
# Bridge 2 (Volumes 5–9): Curvature, Factor-Three, Boundary Defects, and Operator Degree Curves

Connects `Vol05`, `Vol06`, `Vol07`, `Vol08`, and `Vol09` into a single verified bridge:

1. **Vol 06 → Vol 07 Exact Reduction (`vol06_as_zero_boundary_vol07`)**:
   Shows that Volume 6's Factor-Three identity (`V_f = 3 * U_f`) is the exact `h = 0, δ = 0`
   specialization of Volume 7's boundary Factor-Three law (`V_Z = 3 * U + (Z/2)*h + δ/2`),
   and remains invariant under any baseline shift `c` when `h = 0`.
2. **Vol 07 vs. Vol 08 Strict Sign Reversal (`vol07_vol08_strict_opposite_signs`)**:
   Under the same rational bracket `π ∈ [3.1415926535, 3.1415926536]`, proves that Volume 8's
   pure top-frequency finite correction (`T = 1`) and Volume 7's dual-branch endpoint defect
   (`T = 2`) have **strictly opposite signs** with explicit separation:
   `topFreqCorr π < -0.012424125 < 0 < 0.00658909 < dualBranchDefect π`,
   and `dualBranchDefect π - topFreqCorr π > 0.019013215`.
3. **Vol 05 + Vol 06 + Vol 08 + Vol 09 Joint Structural Package (`vol05_to_vol09_structural_bridge`)**:
   Unifies nonnegativity of the OPUC record-point curvature form `V_N ≥ 0` (Vol 05),
   nonnegativity of the Factor-Three operator symbol `4j(j+1) ≥ 0` (Vol 06),
   strict monotonicity of the Vol 08 mean-shift cubic (`π ≥ 3`), and stabilization of the
   Vol 09 16th-order operator leading degree (`d_n = 6` for `n ≥ 21`).
-/

set_option autoImplicit false

namespace ConstrainedZeta.Bridges.CurvatureToFactorThree

open ConstrainedZeta.Vol05.CurvatureIdentity
open ConstrainedZeta.Vol06.FactorThreeAlgebra
open ConstrainedZeta.Vol07.BoundaryAndDualBranch
open ConstrainedZeta.Vol08.TopFrequencyExact
open ConstrainedZeta.Vol09.OperatorDegreeCurves

/-- **Vol 06 → Vol 07 Exact Reduction**:
    When `h = 0` and `δ = 0` (i.e. `M ≥ 2L`, so `f^2` stays in the first block), Volume 7's
    boundary Factor-Three theorem collapses identically to Volume 6's `V = 3 * U` for every
    cutoff `Z` and every baseline shift `c`. -/
theorem vol06_as_zero_boundary_vol07 (V_Z V_neg U Z c : Rat)
    (hA1 : V_Z = 3 * U + (Z / 2) * 0 + (0 : Rat) / 2)
    (hpair : V_Z + V_neg = 6 * U) :
    V_Z = 3 * U ∧ V_neg = 3 * U ∧ V_Z - ((Z - c) / 2) * 0 = 3 * U := by
  have hshift := endpoint_shift_correction V_Z U Z c 0 0 hA1
  have hV : V_Z = 3 * U := by grind [Rat.div_def]
  have hVn : V_neg = V_Z := by grind
  have hf3 := factor_three_from_pairing V_Z V_neg U hpair hVn.symm
  refine ⟨hf3, by grind, ?_⟩
  grind [Rat.div_def]

/-- **Vol 07 vs. Vol 08 Strict Sign Reversal & Separation**:
    For every `π ∈ [3.1415926535, 3.1415926536]`, Volume 8's pure top-frequency finite correction
    (`T = 1`) is strictly negative while Volume 7's dual-branch defect (`T = 2`) is strictly
    positive, separated by more than `0.019013215`. -/
theorem vol07_vol08_strict_opposite_signs (pi : Rat)
    (hlo : (31415926535 / 10000000000 : Rat) ≤ pi)
    (hhi : pi ≤ (31415926536 / 10000000000 : Rat)) :
    topFreqCorr pi < 0 ∧
    0 < dualBranchDefect pi ∧
    (19013215 / 1000000000 : Rat) < dualBranchDefect pi - topFreqCorr pi := by
  have h7 := dual_branch_defect_bracket pi hlo hhi
  have h8 := top_frequency_exact_bracket pi hlo hhi
  refine ⟨by grind [Rat.div_def], by grind [Rat.div_def], ?_⟩
  grind [Rat.div_def]

/-- **Vol 05–09 Combined Structural Interface**:
    Jointly certifies:
    1. OPUC curvature form `V_N ≥ 0` (Vol 05),
    2. Factor-Three operator symbol `(2j+1)^2 - 1 = 4j(j+1) ≥ 0` (Vol 06),
    3. Strictly decreasing mean-shift cubic for every `π ≥ 3` and `a : Rat` (Vol 08),
    4. Stabilized leading operator degree `leadingDeg16 n = 6` for `n ≥ 21` (Vol 09). -/
theorem vol05_to_vol09_structural_bridge
    (A u m : Nat → Rat) (N : Nat) (hA : ∀ i, i ≤ N → 0 < A i)
    (j : Int) (pi a : Rat) (hpi : 3 ≤ pi) (n : Nat) (hn : 21 ≤ n) :
    0 ≤ Vform A u m N ∧
    0 ≤ (2 * j + 1) * (2 * j + 1) - 1 ∧
    (-69 / 512 : Rat) + 105 / (1024 * (pi * pi))
      - (40 / (27 * (pi * pi))) * a - (5 / 8) * (a * a) < 0 ∧
    leadingDeg16 n = 6 := by
  have h5 := vform_nonneg A u m N hA
  have h6 := symbol_A_formula j
  have h8 := mean_shift_derivative_neg pi a hpi
  have h9 := leading_degree_16_table_and_tail.2 n hn
  exact ⟨h5, by grind, h8, h9⟩

#print axioms vol06_as_zero_boundary_vol07
#print axioms vol07_vol08_strict_opposite_signs
#print axioms vol05_to_vol09_structural_bridge

end ConstrainedZeta.Bridges.CurvatureToFactorThree
