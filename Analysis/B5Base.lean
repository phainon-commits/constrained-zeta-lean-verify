import Analysis.HiddenModel

/-! Volume II, B5. Laws on the distinct failure patterns in a finite certificate.
The empty atom is the all-pass moment on the tested coordinates. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

def atom (B : Labels) (p : Law) (S T : Labels) : ℝ :=
  ∑ H ∈ B.powerset, if H ∩ S = T then p H else 0

def pass (B : Labels) (p : Law) (S : Labels) : ℝ := atom B p S ∅

def support (B : Labels) (p : Law) : Finset Labels :=
  B.powerset.filter fun H => 0 < p H

def Match (B : Labels) (k : ℕ) (p q : Law) : Prop :=
  ∀ I ⊆ B, I.card ≤ k → pass B p I = pass B q I

def Minimal (B : Labels) (p : Law) : Prop :=
  pass B p B = 0 ∧ ∀ I : Labels, I ⊂ B → 0 < pass B p I

def singles (B : Labels) : Finset Labels := B.image fun i => {i}

def oddPart (S : Labels) : Finset Labels := S.powerset.filter (fun T => Odd T.card)
def evenPart (S : Labels) : Finset Labels := S.powerset.filter (fun T => Even T.card)

def cost (l k : ℕ) := l + 2^k - k - 1

end
end ConstrainedZeta.Hidden.B5
