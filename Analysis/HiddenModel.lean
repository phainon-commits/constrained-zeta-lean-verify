import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Volume 2B §1. Probability laws live on the b-subsets of a finite
label universe U. Values of their mass functions off this domain are ignored. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

abbrev Labels := Finset ℕ
abbrev Law := Labels → ℝ

def IsLaw (D : Finset Labels) (p : Law) : Prop :=
  (∀ H ∈ D, 0 ≤ p H) ∧ ∑ H ∈ D, p H = 1

def longMass (b : ℕ) (_H : Labels) : ℝ := 1 / ((2*b).choose b : ℝ)

def correction (b r j : ℕ) : ℝ :=
  (-1 : ℝ)^j * ((2*b-r).choose b : ℝ) / ((2*b-r).choose (b-j) : ℝ)

def shortMass (b r : ℕ) (R H : Labels) : ℝ :=
  (1 - correction b r (H ∩ R).card) / ((2*b).choose b : ℝ)

/-- Every positive-mass failure pattern has at least one label in S. -/
def Hits (U : Labels) (b : ℕ) (p : Law) (S : Labels) : Prop :=
  ∀ H ∈ U.powersetCard b, 0 < p H → ¬ Disjoint S H

def Shortest (U : Labels) (b : ℕ) (p : Law) (t : ℕ) : Prop :=
  (∃ S ⊆ U, S.card = t ∧ Hits U b p S) ∧
  ∀ S ⊆ U, Hits U b p S → t ≤ S.card

def Win (b r : ℕ) (R S : Labels) : Prop :=
  b < S.card ∨ R ⊆ S ∨ (S.card = b ∧ Even r ∧ Disjoint S R)

instance (b r : ℕ) (R S : Labels) : Decidable (Win b r R S) := by
  unfold Win
  infer_instance

def outputs (U : Labels) (s : ℕ) := U.powerset.filter fun S => S.card ≤ s

def score (U : Labels) (b r s : ℕ) (p : Law) (R : Labels) : ℝ :=
  ∑ S ∈ outputs U s, if Win b r R S then p S else 0

def value (b r s : ℕ) : ℝ :=
  if b < s then 1 else
    ((s.choose r : ℝ) / ((2*b).choose r : ℝ)) *
      (if s = b ∧ Even r then 2 else 1)

end
end ConstrainedZeta.Hidden
