import Std

namespace RecordProjection

/-- G(5), before taking the relevant powers of V_m and V_n. -/
theorem near_anchor_ratio (a oldValue newValue : Rat)
    (hOld : 0 < oldValue) (hNested : oldValue ≤ newValue)
    (hProject : a*oldValue/2 ≤ newValue+(1+a)*oldValue/8) :
    a ≤ 3*(newValue/oldValue) := by
  have hraw : a*oldValue ≤ 3*newValue := by grind [Rat.div_def]
  have hdiv : (newValue/oldValue)*oldValue = newValue :=
    Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right _ hOld
  calc
    _ ≤ 3*newValue := hraw
    _ = (3*(newValue/oldValue))*oldValue := by grind

/-- Uniform contracted prefactor after canceling the V_n^b ratio. -/
theorem near_prefactor (decay error : Rat)
    (hd : decay ≤ 1/16) (he : error ≤ 1/16) :
    3*decay+4*error ≤ 1 := by
  grind [Rat.div_def]

theorem denominator_cancels_value_ratio (nD mD oldPow newPow : Rat)
    (hOld : oldPow ≠ 0) (hMD : mD ≠ 0) (hNew : newPow ≠ 0) :
    ((newPow/oldPow)*(nD*oldPow))/(mD*newPow) = nD/mD := by
  have h₁ : (newPow/oldPow)*oldPow = newPow := Rat.div_mul_cancel hOld
  have h₂ : (nD/mD)*mD = nD := Rat.div_mul_cancel hMD
  have hProd : mD*newPow ≠ 0 := by grind
  have h₃ : (((newPow/oldPow)*(nD*oldPow))/(mD*newPow))*(mD*newPow) =
      (newPow/oldPow)*(nD*oldPow) := Rat.div_mul_cancel hProd
  grind

/-- G(10) keeps the large reference in the denominator. -/
theorem far_anchor_ratio (a oldPoint newPoint error : Rat)
    (hGap : 0 < newPoint-error)
    (hProject : a*newPoint ≤ oldPoint+(1+a)*error) :
    a ≤ (oldPoint+error)/(newPoint-error) := by
  have hprod : a*(newPoint-error) ≤ oldPoint+error := by grind
  have hcancel : ((oldPoint+error)/(newPoint-error))*(newPoint-error) = oldPoint+error :=
    Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right _ hGap
  rw [hcancel]
  exact hprod

/-- x models e^(c₂Q/4). No exponential computation is needed. -/
theorem far_projection_exponent (x p a oldPoint newPoint error : Rat)
    (hX : 1 ≤ x) (hP : 0 < p) (hA : 0 ≤ a)
    (hOld : oldPoint ≤ p*x) (hNew : p*x^4 ≤ newPoint)
    (hErr : error ≤ p/2)
    (hProject : a*newPoint ≤ oldPoint+(1+a)*error) :
    a*x^3 ≤ 4 := by
  have hx0 : 0 ≤ x := by grind
  have hsq : 1 ≤ x*x := by
    have hx1 := Rat.mul_le_mul_of_nonneg_right hX hx0
    grind
  have hcube : 1 ≤ x*x*x := by
    have hx1 := Rat.mul_le_mul_of_nonneg_right hsq hx0
    grind
  have hquartic : 1 ≤ x^4 := by
    have hx1 := Rat.mul_le_mul_of_nonneg_right hcube hx0
    grind
  have hhalf : p/2*x^4 ≤ newPoint-error := by
    have hm := Rat.mul_le_mul_of_nonneg_left hquartic (by grind [Rat.div_def] : 0 ≤ p/2)
    grind [Rat.div_def]
  have hlow : a*(p/2*x^4) ≤ a*(newPoint-error) :=
    Rat.mul_le_mul_of_nonneg_left hhalf hA
  have hhigh : a*(newPoint-error) ≤ (3/2)*p*x := by
    have hm := Rat.mul_le_mul_of_nonneg_left hX (by grind [Rat.div_def] : 0 ≤ p/2)
    grind [Rat.div_def]
  have hc : (a*x^3)*(p*x/2) ≤ 4*(p*x/2) := by
    have hm := Rat.mul_nonneg (Rat.le_of_lt hP) (by grind : 0 ≤ x)
    grind [Rat.div_def]
  apply Rat.le_of_mul_le_mul_right hc
  have hp := Rat.mul_pos hP (by grind : 0 < x)
  grind [Rat.div_def]

theorem far_early_polynomial_cap (x p a z error : Rat)
    (hX : 1 ≤ x) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hZ : z ≤ p*x) (he : error ≤ p) (hDecay : a*x^3 ≤ 4) :
    a*z+(1+a)*error ≤ 9*p := by
  have hx0 : 0 ≤ x := by grind
  have hsq : 1 ≤ x*x := by
    have hx1 := Rat.mul_le_mul_of_nonneg_right hX hx0
    grind
  have hcube : x ≤ x^3 := by
    have hx1 := Rat.mul_le_mul_of_nonneg_right hsq hx0
    grind
  have hax : a*x ≤ 4 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hcube ha
    grind
  have hA4 : a ≤ 4 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hX ha
    grind
  have hprod := Rat.mul_le_mul_of_nonneg_right hax hp
  have hprod' := Rat.mul_le_mul_of_nonneg_right hA4 hp
  have h₁ := Rat.mul_le_mul_of_nonneg_left hZ ha
  have h₂ := Rat.mul_le_mul_of_nonneg_left he (by grind : 0 ≤ 1+a)
  grind

/-- Clear the square root in G(12)–(13). -/
theorem growth_product (n m oldType newType root B C value : Rat)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : C ≤ B) (hRoot : 0 ≤ root) (hNew : 0 < newType)
    (hSquare : root^2 * newType = oldType)
    (hBad : B*n^2 < value)
    (hUpper : value ≤ C*max (n^2) (m^2*root)) :
    B^2*n^4*newType ≤ C^2*m^4*oldType := by
  have hn2 := Rat.mul_nonneg hn hn
  have hm2 := Rat.mul_nonneg hm hm
  rw [Rat.max_def] at hUpper
  by_cases hBranch : n^2 ≤ m^2*root
  · rw [if_pos hBranch] at hUpper
    have hLow : 0 ≤ B*n^2 := Rat.mul_nonneg hB (by grind)
    have hHi : 0 ≤ C*m^2*root := Rat.mul_nonneg (Rat.mul_nonneg hC (by grind)) hRoot
    have hOrder : B*n^2 ≤ C*m^2*root := by grind
    have ht₁ := Rat.mul_le_mul_of_nonneg_right hOrder hLow
    have ht₂ := Rat.mul_le_mul_of_nonneg_left hOrder hHi
    have hs : (B*n^2)^2 ≤ (C*m^2*root)^2 := by grind
    have hp := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt hNew)
    have heq : (C*m^2*root)^2*newType = C^2*m^4*oldType := by
      calc
        _ = C^2*m^4*(root^2*newType) := by grind
        _ = _ := by rw [hSquare]
    grind
  · rw [if_neg hBranch] at hUpper
    have h := Rat.mul_le_mul_of_nonneg_right hBC (by grind : 0 ≤ n^2)
    grind

theorem far_log_window (i l margin reserve oldLog newLog : Rat)
    (hl : 2*i ≤ l) (hr : 4*margin ≤ reserve)
    (hOld : 2*i+reserve ≤ oldLog) (hNew : newLog ≤ 3*l) :
    newLog-oldLog ≤ 4*(l-i-margin) := by
  grind

#print axioms near_anchor_ratio
#print axioms near_prefactor
#print axioms denominator_cancels_value_ratio
#print axioms far_anchor_ratio
#print axioms far_projection_exponent
#print axioms far_early_polynomial_cap
#print axioms growth_product
#print axioms far_log_window

end RecordProjection
