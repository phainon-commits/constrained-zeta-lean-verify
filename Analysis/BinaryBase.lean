import Analysis.HiddenModel
import Mathlib.Data.ZMod.Basic

/-! Volume II B §5. Messages parametrize a binary linear code without
repetitions. Over the two-element field additivity is linearity. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Code
open Finset
noncomputable section

abbrev Bit := ZMod 2

variable {M X : Type} [AddCommGroup M] [Fintype X]

structure Binary (F : M → X → Bit) : Prop where
  inj : Function.Injective F
  add : ∀ u v x, F (u+v) x = F u x + F v x

def DualGt (F : M → X → Bit) (k : ℕ) : Prop :=
  ∀ S : Finset X, S.Nonempty → S.card ≤ k → ∃ u, ∑ x ∈ S, F u x ≠ 0

def weight (F : M → X → Bit) (u : M) : ℕ := (univ.filter (fun x => F u x ≠ 0)).card

def MinWeight (F : M → X → Bit) (D : ℕ) : Prop :=
  (∀ u, u ≠ 0 → D ≤ weight F u) ∧ ∃ u, u ≠ 0 ∧ weight F u = D

def Hits (F : M → X → Bit) (S : Finset X) : Prop :=
  ∀ u, u ≠ 0 → ∃ x ∈ S, F u x ≠ 0

def Robust (F : M → X → Bit) (S : Finset X) : Prop :=
  ∀ σ : Equiv.Perm X, Hits (fun u x => F u (σ x)) S

def Shortest (P : Finset X → Prop) (n : ℕ) : Prop :=
  (∃ S, S.card = n ∧ P S) ∧ ∀ S, P S → n ≤ S.card

omit [Fintype X] in
theorem Binary.zero {F : M → X → Bit} (h : Binary F) (x : X) : F 0 x = 0 := by
  have e := h.add 0 0 x
  rw [zero_add] at e
  exact (add_left_cancel (show F 0 x + F 0 x = F 0 x + 0 by rw [← e,add_zero]))

end
end ConstrainedZeta.Hidden.Code
