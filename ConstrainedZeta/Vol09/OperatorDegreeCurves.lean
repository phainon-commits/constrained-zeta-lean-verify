import ConstrainedZeta.Vol09.Elimination

/-!
# Volume 9: Degree Arithmetic and Modular Rank Certificates (Theorem 黄1)

Checks the leading-degree formula numerically, the arithmetic in the quotient bound, and finite-field
full-rank certificate identities from Volume 9 (`黄-十六阶和十八阶方程的完整次数曲线.md`)
in pure Lean 4.33.1 (`import Std`, zero `sorry`, zero custom axioms):

1. **Vol 9 黄1 §2 — Forced Multiplicity & Leading Degree Curve (`leading_degree_16_formula`)**:
   For `n = 16 + t`, the forced origin multiplicity is `max(11 - t, 6)`, and adding the 10 apparent
   singularities at `t = 0` yields the exact table `d_16 = 21, d_17 = 10, ..., d_21 = 6, d_n = 6 (n ≥ 21)`.
2. **Vol 9 黄1 §3 — 17th-Order Quotient Degree Bound (`quotient_17_degree_bound`)**:
   With `deg(A) ≤ 21`, `deg(H(z^2)) ≤ 4`, `deg(P(z^2)) = 10`, the quotient `(H(z^2) z⁻¹ D A + K(z^2) A) / P(z^2)`
   has degree at most `21 + 4 - 10 = 15`, with `6` unknowns > `5` linear constraints guaranteeing a
   non-trivial solution.
3. **Vol 9 黄1 §4 — Finite-Field Full-Rank Certificate (`mod_65521_sqrt5_witness`, `full_rank_table_verified`)**:
   Verifies `12017^2 ≡ 5 (mod 65521)` (the exact `√5` embedding in `𝔽_65521`), and verifies all 8
   rows for BOTH period matrices by replaying the row combinations and testing their distinct leading
   columns and pivot products. The analytic reduction to these rows is external.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol09.OperatorDegreeCurves

/-- Forced origin multiplicity `max(11 - t, 6)` for order `n = 16 + t`. -/
def originMult16 (t : Nat) : Nat :=
  max (11 - t) 6

/-- Leading degree `d_n` for the 16th-order operator (`n ≥ 16`). -/
def leadingDeg16 (n : Nat) : Nat :=
  if n = 16 then originMult16 0 + 10 else originMult16 (n - 16)

/-- **Vol 9 Theorem 黄1 (§2)**: Exact leading-degree values and stabilization at `6` for `n ≥ 21`. -/
theorem leading_degree_16_table_and_tail :
    (leadingDeg16 16 = 21 ∧ leadingDeg16 17 = 10 ∧ leadingDeg16 18 = 9 ∧
     leadingDeg16 19 = 8 ∧ leadingDeg16 20 = 7 ∧ leadingDeg16 21 = 6 ∧
     leadingDeg16 22 = 6 ∧ leadingDeg16 23 = 6) ∧
    (∀ n : Nat, 21 ≤ n → leadingDeg16 n = 6) := by
  constructor
  · decide
  · intro n hn
    unfold leadingDeg16 originMult16
    have hneq : n ≠ 16 := by omega
    simp only [hneq, ↓reduceIte]
    omega

/-- **Vol 9 Theorem 黄1 (§3)**: Degree bound `21 + 4 - 10 = 15` and 6-unknowns > 5-constraints
    dimension arithmetic for the 17th-order quotient operator `(H(z^2) z⁻¹ DA + K(z^2) A) / P(z^2)`. -/
theorem quotient_17_degree_bound :
    (21 + 4 - 10 = 15) ∧ (3 + 3 > 5) := by
  decide

/-- **Vol 9 Theorem 黄1 (§4)**: Exact modular square root `12017^2 ≡ 5 (mod 65521)`. -/
theorem mod_65521_sqrt5_witness :
    (12017 * 12017) % 65521 = 5 := by
  decide

open ConstrainedZeta.Vol09.Rank

/-- All 16 modular row certificates, in order (n, frequency). The replay
derives the input rows from the period matrices, checks every pivot and
checks the specified product. No inference about analytic minimality is made. -/
theorem full_rank_table_verified :
    verify period3 16 20 357 43364 hints3_16 = true ∧
    verify period5 16 20 357 17811 hints5_16 = true ∧
    verify period3 17 14 270 50019 hints3_17 = true ∧
    verify period5 17 14 270 53595 hints5_17 = true ∧
    verify period3 18 10 209 15308 hints3_18 = true ∧
    verify period5 18 10 209 58349 hints5_18 = true ∧
    verify period3 19 9 200 58937 hints3_19 = true ∧
    verify period5 19 9 200 26344 hints5_19 = true ∧
    verify period3 20 8 189 43097 hints3_20 = true ∧
    verify period5 20 8 189 9594 hints5_20 = true ∧
    verify period3 21 7 176 11593 hints3_21 = true ∧
    verify period5 21 7 176 32437 hints5_21 = true ∧
    verify period3 22 6 161 8442 hints3_22 = true ∧
    verify period5 22 6 161 37252 hints5_22 = true ∧
    verify period3 23 5 144 52521 hints3_23 = true ∧
    verify period5 23 5 144 64720 hints5_23 = true :=
  ⟨replay3_16, replay5_16, replay3_17, replay5_17,
   replay3_18, replay5_18, replay3_19, replay5_19,
   replay3_20, replay5_20, replay3_21, replay5_21,
   replay3_22, replay5_22, replay3_23, replay5_23⟩

#print axioms leading_degree_16_table_and_tail
#print axioms quotient_17_degree_bound
#print axioms mod_65521_sqrt5_witness
#print axioms full_rank_table_verified

end ConstrainedZeta.Vol09.OperatorDegreeCurves
