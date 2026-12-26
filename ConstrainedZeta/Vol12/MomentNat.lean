/- Integer recurrence behind Chapters C and E. No mathlib or computation axiom.
   fac m = m! and D m = (-1)^m M_m.
   The integral evaluation M_(m+1) = 1 - (m+1) M_m is a paper step.
   Below we check the signed recurrence and rational inequalities on Nat. -/
set_option autoImplicit false
namespace Drift.Moment

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def D : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*(D (n+1)+D n)

theorem recD (n : Nat) : D (n+2) = (n+1)*(D (n+1)+D n) := by
  rw [D]

theorem recFac (n : Nat) : fac (n+2) = (n+1)*(fac (n+1)+fac n) := by
  change (n+1+1)*fac (n+1) = _
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  rfl

theorem nextOdd (n : Nat) (h : D (n+1) = (n+1)*D n + 1) :
    D (n+2) + 1 = (n+2)*D (n+1) := by
  rw [recD, Nat.mul_add, Nat.add_assoc, ← h, Nat.succ_mul (n+1)]

theorem nextEven (n : Nat) (h : D (n+1) + 1 = (n+1)*D n) :
    D (n+2) = (n+2)*D (n+1) + 1 := by
  rw [recD, Nat.mul_add, ← h, ← Nat.add_assoc, Nat.succ_mul (n+1)]

theorem signed_recurrence (k : Nat) :
    D (2*k+1) + 1 = (2*k+1)*D (2*k) ∧
    D (2*k+2) = (2*k+2)*D (2*k+1) + 1 := by
  induction k with
  | zero => exact ⟨by decide +kernel, by decide +kernel⟩
  | succ k ih =>
    rw [Nat.mul_succ 2 k]
    have h := nextOdd (2*k+1) ih.2
    exact ⟨h, nextEven (2*k+2) h⟩

def Bounds (n : Nat) : Prop := fac n ≤ 3*D n ∧ 2*D n ≤ fac n

theorem step (n : Nat) (a : Bounds n) (b : Bounds (n+1)) : Bounds (n+2) := by
  unfold Bounds
  rw [recD, recFac]
  constructor
  · rw [Nat.mul_left_comm 3, Nat.mul_add 3]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add b.1 a.1)
  · rw [Nat.mul_left_comm 2, Nat.mul_add 2]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add b.2 a.2)

theorem pair_bounds (k : Nat) : Bounds (k+2) ∧ Bounds (k+3) := by
  induction k with
  | zero => exact ⟨by unfold Bounds; decide +kernel, by unfold Bounds; decide +kernel⟩
  | succ k ih => exact ⟨ih.2, step (k+2) ih.1 ih.2⟩

theorem bounds (k : Nat) : fac (k+2) ≤ 3*D (k+2) ∧ 2*D (k+2) ≤ fac (k+2) :=
  (pair_bounds k).1

/-- After normalization, row j=k+1 has diagonal modulus at least 1/4. -/
theorem diagonal (k : Nat) :
    fac (k+3) ≤ 4*((k+2)*D (k+2)) := by
  cases k with
  | zero => decide +kernel
  | succ n =>
    have h : 3*(n+4) ≤ 4*(n+3) := by
      rw [Nat.mul_add 3, Nat.mul_add 4]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (show 3 ≤ 4 by decide)) (Nat.le_refl _)
    change fac (n+4) ≤ 4*((n+3)*D (n+3))
    calc
      fac (n+4) = (n+4)*fac (n+3) := rfl
      _ ≤ (n+4)*(3*D (n+3)) :=
        Nat.mul_le_mul_left _ (bounds (n+1)).1
      _ = 3*(n+4)*D (n+3) := by rw [Nat.mul_left_comm (n+4), Nat.mul_assoc 3]
      _ ≤ 4*(n+3)*D (n+3) := Nat.mul_le_mul_right _ h
      _ = 4*((n+3)*D (n+3)) := Nat.mul_assoc _ _ _

theorem diagonal_sharp : fac 4 = 4*(3*D 3) := by decide +kernel
theorem one_third_fails : ¬ (fac 4 ≤ 3*(3*D 3)) := by decide +kernel

#print axioms signed_recurrence
#print axioms bounds
#print axioms diagonal
#print axioms diagonal_sharp
#print axioms one_third_fails
end Drift.Moment
