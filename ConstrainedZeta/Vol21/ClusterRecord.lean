import Std

namespace ClusterRecord

theorem floor_cannot_realize_peak (u next lo hi A B : Rat)
    (hA : 0 ≤ A) (hAB : A < B) (hhi : 0 < hi) (hS : lo ≤ hi)
    (hu : u = A*lo) (hNext : B*hi < next) :
    u < next := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hS hA
  have h₂ := Rat.mul_lt_mul_of_pos_right hAB hhi
  grind

theorem hidden_record_above_gate (u sLate sOld D l a : Rat)
    (hs : 0 < sOld) (hD : 0 < D) (hDa : D*a ≤ l)
    (hLate : sLate ≤ D*u) (hOld : l*sOld ≤ sLate) :
    a*sOld ≤ u := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hDa (show 0 ≤ sOld by grind)
  have h₂ : D*(a*sOld) ≤ D*u := by
    calc
      D*(a*sOld) = (D*a)*sOld := by grind
      _ ≤ l*sOld := h₁
      _ ≤ sLate := hOld
      _ ≤ D*u := hLate
  by_cases hh : a*sOld ≤ u
  · exact hh
  · have hlt : u < a*sOld := by grind
    have hlt' := Rat.mul_lt_mul_of_pos_left hlt hD
    grind

theorem two_stage_record (value hidden initial D : Rat)
    (hD : 0 ≤ D) (h₁ : value ≤ D*hidden) (h₂ : hidden ≤ D*initial) :
    value ≤ D^2*initial := by
  have h := Rat.mul_le_mul_of_nonneg_left h₂ hD
  calc
    value ≤ D*hidden := h₁
    _ ≤ D*(D*initial) := h
    _ = D^2*initial := by grind

theorem projection_chain_step (next previous old weight product steps err : Rat)
    (hW : 0 ≤ weight) (hP : 1 ≤ product) (hE : 0 ≤ err)
    (hNext : next ≤ weight*(previous+err))
    (hPrevious : previous ≤ product*(old+steps*err)) :
    next ≤ (weight*product)*(old+(steps+1)*err) := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hP hE
  have h₂ : previous+err ≤ product*(old+(steps+1)*err) := by
    calc
      previous+err ≤ product*(old+steps*err)+product*err := by grind
      _ = product*(old+(steps+1)*err) := by grind
  have h := Rat.mul_le_mul_of_nonneg_left h₂ hW
  calc
    next ≤ weight*(previous+err) := hNext
    _ ≤ weight*(product*(old+(steps+1)*err)) := h
    _ = (weight*product)*(old+(steps+1)*err) := by grind

theorem compressed_gap
    (oldEnd nextStart oldHeight nextHeight fullHeight good margin drift shortHeight length : Rat)
    (hGood : nextStart-oldEnd-1 ≤ good)
    (hDrift : fullHeight-nextHeight ≤ drift)
    (hWindow : margin-1+shortHeight/4 ≤ length)
    (hLong : length ≤ nextStart-oldEnd-1)
    (hCase : nextHeight-oldHeight ≤ 4*(nextStart-oldEnd-margin) ∨
             nextHeight-oldHeight ≤ shortHeight) :
    margin-1-drift/4 ≤ good-(fullHeight-oldHeight)/4 := by
  rcases hCase with ha | hb
  · grind [Rat.div_def]
  · grind [Rat.div_def]

theorem compressed_ratio
    (q sigma e f oldHeight startHeight endHeight drift good err1 err2 : Rat)
    (hq : 0 < q) (hs : 0 < sigma) (hRel : sigma*(q+1)=4*q)
    (hGood : f-e-1 ≤ good) (hDrift : endHeight-startHeight ≤ drift)
    (hNew : startHeight/sigma ≤ f+err1) (hOld : 2*e ≤ oldHeight+err2) :
    (endHeight-q*oldHeight)/(4*q) ≤
      good-(endHeight-oldHeight)/4+1+err1+err2/2+drift/sigma := by
  have hq0 : 4*q ≠ 0 := by grind
  have hs0 : sigma ≠ 0 := by grind
  have h₁ : (endHeight/sigma)*sigma = endHeight := Rat.div_mul_cancel hs0
  have h₂ : ((endHeight-q*oldHeight)/(4*q))*(4*q) = endHeight-q*oldHeight :=
    Rat.div_mul_cancel hq0
  have h₃ : (startHeight/sigma)*sigma = startHeight := Rat.div_mul_cancel hs0
  have h₄ : (drift/sigma)*sigma = drift := Rat.div_mul_cancel hs0
  have hh : endHeight/sigma ≤ startHeight/sigma+drift/sigma := by
    by_cases H : endHeight/sigma ≤ startHeight/sigma+drift/sigma
    · exact H
    · have hlt : startHeight/sigma+drift/sigma < endHeight/sigma := by grind
      have ha := Rat.mul_lt_mul_of_pos_right hlt hs
      have hb : (startHeight/sigma+drift/sigma)*sigma = startHeight+drift := by grind
      grind
  have heq : endHeight/sigma-endHeight/4-oldHeight/4 =
      (endHeight-q*oldHeight)/(4*q) := by
    grind [Rat.div_def]
  rw [← heq]
  grind [Rat.div_def]

#print axioms floor_cannot_realize_peak
#print axioms hidden_record_above_gate
#print axioms two_stage_record
#print axioms projection_chain_step
#print axioms compressed_gap
#print axioms compressed_ratio

end ClusterRecord

