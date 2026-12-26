import Analysis.B5Exact

/-! Volume II, B6. Average pass moments on distinct labels and retained orders. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5
noncomputable section

def avg (B : Labels) (p : Law) (r : ℕ) : ℝ :=
  (∑ I ∈ B.powersetCard r, pass B p I) / (B.card.choose r : ℝ)

def singleRef (B : Labels) (p : Law) : Prop :=
  IsLaw B.powerset p ∧ ∀ H ∈ support B p, H.card = 1

def slope (k j : ℕ) : ℝ := (1/(k:ℝ) + 1/(j:ℝ)) / ((k:ℝ) - j)
def coeff (l k j : ℕ) : ℝ := (l:ℝ)/k + slope k j * l * ((l:ℝ)-k)

structure Orders (J : Finset ℕ) (l k j : ℕ) : Prop where
  range : ∀ r ∈ J, 1 ≤ r ∧ r ≤ l
  top : k ∈ J
  maximal : ∀ r ∈ J, r ≤ k
  lower : j ∈ J
  lt : j < k
  best : ∀ r ∈ J, r < k → slope k j ≤ slope k r

def closeAvg (B : Labels) (p q : Law) (r : ℕ) (ε : ℝ) :=
  |avg B q r - avg B p r| ≤ ε

def closeEach (B : Labels) (p q : Law) (J : Finset ℕ) (ε : ℝ) :=
  ∀ I ⊆ B, I.card ∈ J → |pass B q I - pass B p I| ≤ ε


def perturbCost (l k j : ℕ) : ℝ :=
  coeff l k j + slope k j * l * ((l:ℝ) - 1)

def profile (k j r : ℕ) : ℝ :=
  (r:ℝ) / k + slope k j * r * ((r:ℝ) - k)

def Third (l : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, r+3 ≤ l → u (r+3) - 3*u (r+2) + 3*u (r+1) - u r ≤ 0

end
end ConstrainedZeta.Hidden.B6
