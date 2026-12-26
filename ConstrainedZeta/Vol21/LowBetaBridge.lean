import Std

namespace LowBetaBridge

def eulerStep (j : Int) (v : Int × Int × Int × Int) :
    Int × Int × Int × Int :=
  ((j-2)*v.1,
   j*v.1+(j-3)*v.2.1,
   (j-1)*v.2.1+(j-4)*v.2.2.1,
   (j-2)*v.2.2.1+(j-5)*v.2.2.2)

theorem degree_four_rows :
    eulerStep 4 (1,0,0,0) = (2,4,0,0) ∧
    eulerStep 4 (2,4,0,0) = (4,12,12,0) ∧
    eulerStep 4 (4,12,12,0) = (8,28,36,24) := by
  decide

theorem transition_margin (j v x gap tau : Rat)
    (hj : 4 ≤ j) (hv : v ≤ 2) (hGap : 0 ≤ gap)
    (hWidth : gap ≤ 3*tau)
    (hClose : 1-2*tau ≤ x) (hSmall : tau ≤ 1/8) :
    2*(1-2*tau)*gap ≤ 3*tau*((j-v-2)*gap+(j-v)*x) := by
  have h₁ : 0 ≤ (j-v-2)*gap :=
    Rat.mul_nonneg (by grind) hGap
  have h₂ : 0 ≤ x := by grind
  have h₃ : 2*x ≤ (j-v)*x :=
    Rat.mul_le_mul_of_nonneg_right (by grind) h₂
  have h₄ : 2*(1-2*tau) ≤ 2*x :=
    Rat.mul_le_mul_of_nonneg_left hClose (by decide)
  have h₅ : 0 ≤ 2*(1-2*tau) := by grind
  have h₆ : 2*(1-2*tau) ≤ (j-v-2)*gap+(j-v)*x := by grind
  have h₇ := Rat.mul_le_mul_of_nonneg_left hWidth h₅
  have h₈ := Rat.mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 3*tau by grind)
  grind

theorem cube_mono (a b : Rat) (h₁ : 0 ≤ a) (h₂ : a ≤ b) :
    a^3 ≤ b^3 := by
  have h₃ : 0 ≤ b := by grind
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₂ h₁
  have h₅ := Rat.mul_le_mul_of_nonneg_right h₂ h₃
  have h₆ : a*a ≤ b*b := by grind
  have h₇ := Rat.mul_le_mul_of_nonneg_right h₆ h₁
  have h₈ := Rat.mul_le_mul_of_nonneg_left h₂ (Rat.mul_nonneg h₃ h₃)
  grind

theorem cubic_budget (l k base : Rat)
    (hl : 0 ≤ l) (hlk : l ≤ k) (hbase : k ≤ base^2) :
    l^3 ≤ k^2*base^2 := by
  have h₁ := cube_mono l k hl hlk
  have h₂ := Rat.mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ k^2 from by
      have hk : 0 ≤ k := by grind
      have h := Rat.mul_nonneg hk hk
      grind)
  grind

theorem transfer_exponent (beta alpha nu : Rat)
    (_hBeta : 0 < beta) (hUpper : beta ≤ 1/3)
    (hAlpha : alpha = 1/2+3*beta/4)
    (hNu : nu < beta*(7-3*beta)/2) :
    -3+2*beta+nu+(6-2*beta)*(1-alpha) < 0 ∧
    -3+2*beta+nu < 0 := by
  subst alpha
  have h₁ : 0 ≤ 6-2*beta := by grind
  have h₂ : 0 ≤ 1-(1/2+3*beta/4) := by grind
  have h₃ := Rat.mul_nonneg h₁ h₂
  have h₄ : -3+2*beta+nu+(6-2*beta)*(1-(1/2+3*beta/4)) =
      nu-beta*(7-3*beta)/2 := by
    grind [Rat.div_def]
  grind [Rat.div_def]

theorem normalized_error_step (old new comparison epsilon used : Rat)
    (h₁ : old-comparison ≤ used*epsilon)
    (h₂ : comparison-old ≤ used*epsilon)
    (h₃ : new-old ≤ epsilon)
    (h₄ : old-new ≤ epsilon) :
    new-comparison ≤ (used+1)*epsilon ∧
    comparison-new ≤ (used+1)*epsilon := by
  grind

theorem seam_bounds (left right actual epsilon : Rat)
    (hLeftLower : (1-epsilon)*left ≤ actual)
    (hLeftUpper : actual ≤ (1+epsilon)*left)
    (hRightLower : (1-epsilon)*right ≤ actual)
    (hRightUpper : actual ≤ (1+epsilon)*right) :
    (1-epsilon)*left ≤ (1+epsilon)*right ∧
    (1-epsilon)*right ≤ (1+epsilon)*left := by
  grind

theorem bounded_transfer_step (next previous leftover weight bound used : Rat)
    (hW : 0 ≤ weight) (hW1 : weight ≤ 1) (hB : 0 ≤ used*bound)
    (hPrevU : previous ≤ used*bound) (hPrevL : -used*bound ≤ previous)
    (hErrU : leftover ≤ bound) (hErrL : -bound ≤ leftover)
    (hNext : next = leftover+weight*previous) :
    -(used+1)*bound ≤ next ∧ next ≤ (used+1)*bound := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hPrevU hW
  have h₂ := Rat.mul_le_mul_of_nonneg_left hPrevL hW
  have h₃ := Rat.mul_le_mul_of_nonneg_right hW1 hB
  grind

#print axioms degree_four_rows
#print axioms transition_margin
#print axioms cube_mono
#print axioms cubic_budget
#print axioms transfer_exponent
#print axioms normalized_error_step
#print axioms seam_bounds
#print axioms bounded_transfer_step

end LowBetaBridge
