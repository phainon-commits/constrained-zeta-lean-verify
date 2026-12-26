import Std

namespace ExitWindow

def exitY (height threshold : Rat) : Rat := (height-threshold)/2

def centeredNominal (endpoint totalBad : Rat) : Rat := endpoint/2-totalBad

theorem exit_gate (height threshold offset value : Rat) :
    threshold < value-2*(exitY height threshold+offset) ↔
      height+2*offset < value := by
  unfold exitY
  grind [Rat.div_def]

theorem shifted_exit_nesting (height low high offset : Rat) (profile : Rat → Rat)
    (hThreshold : low ≤ high)
    (hMonotone : ∀ {a b : Rat}, a ≤ b → profile a ≤ profile b)
    (hBad : height+2*offset < profile (exitY height high+offset)) :
    height+2*offset < profile (exitY height low+offset) := by
  have hArg : exitY height high+offset ≤ exitY height low+offset := by
    unfold exitY
    grind [Rat.div_def]
  have h := hMonotone hArg
  grind

theorem two_window_measure (endpoint nominalCore nominalEntry nominalExit realEntry realExit : Rat) :
    centeredNominal endpoint (nominalCore+realEntry+realExit) =
      centeredNominal endpoint (nominalCore+nominalEntry+nominalExit) +
      (nominalEntry-realEntry)+(nominalExit-realExit) := by
  unfold centeredNominal
  grind [Rat.div_def]

theorem interval_defects_add (nominal₁ real₁ nominal₂ real₂ : Rat) :
    (nominal₁+nominal₂)-(real₁+real₂) =
      (nominal₁-real₁)+(nominal₂-real₂) := by
  grind

theorem constant_exit_height (halfWindow height : Rat) :
    halfWindow-((height/2)-(-halfWindow)) = -height/2 := by
  grind [Rat.div_def]

theorem translated_entry (halfWindow thresholdLocation : Rat) :
    halfWindow-(halfWindow-thresholdLocation) = thresholdLocation := by
  grind

theorem nominal_exit_translation (T logT heightOffset logB threshold b : Rat) :
    b*T-3*logT/4-threshold/2-(3*logB/4-heightOffset/2) =
      b*T-3*logT/4-threshold/2-3*logB/4+heightOffset/2 := by
  grind [Rat.div_def]

theorem theta_cancellation
    (driftConstant reciprocal logTheta logDelta logSigma logB logTwo heightOffset : Rat)
    (hDrift : driftConstant*reciprocal = 3*(logTheta-logDelta-logSigma)/4)
    (hB : logB = logSigma-logTwo)
    (hH : heightOffset = 3*logTheta/2) :
    driftConstant*reciprocal+3*logB/4-heightOffset/2 = -3*(logTwo+logDelta)/4 := by
  grind [Rat.div_def]

theorem nominal_cycle_identity
    (q b alpha reciprocal n t logT totalT pastLogs initialT drift threshold exitOffset : Rat)
    (hA : reciprocal*(3*alpha) = 3/4)
    (hB : reciprocal*(q-1) = b-1) (hQ : q*reciprocal = b/2)
    (hSum : (q-1)*totalT = q*t-initialT+3*alpha*pastLogs-drift) :
    centeredNominal (b*t-3*logT/4-threshold/2-exitOffset)
      ((b-1)*totalT-3*(pastLogs+logT)/4-n*(threshold/2+exitOffset)) =
      3*logT/8+(n/2-1/4)*threshold+reciprocal*(initialT+drift)+(n-1/2)*exitOffset := by
  have h := congrArg (fun v : Rat => reciprocal*v) hSum
  unfold centeredNominal
  grind [Rat.div_def]

theorem plateau_multiplier_moves_intercept
    (logB logDelta oldEntry newEntry oldHeight newHeight : Rat) :
    (3*logB/8-3*logDelta/4+newEntry-newHeight/2) -
      (3*logB/8-3*logDelta/4+oldEntry-oldHeight/2) =
      (newEntry-oldEntry)-(newHeight-oldHeight)/2 := by
  grind [Rat.div_def]

theorem periodic_exit_equation (w off period height : Rat)
    (hCross : w = height-2*off) :
    w+2*period = height-2*(off-period) ∧
      (off-period)+(w+2*period)/2 = off+w/2 := by
  grind [Rat.div_def]

theorem entry_exit_budget_scaling
    (oldGood newGood duration drift entryDefect exitDefect : Rat)
    (hGood : oldGood-newGood = duration-drift-entryDefect-exitDefect) :
    newGood = oldGood-duration+drift+entryDefect+exitDefect := by
  grind

#print axioms exit_gate
#print axioms shifted_exit_nesting
#print axioms two_window_measure
#print axioms interval_defects_add
#print axioms constant_exit_height
#print axioms translated_entry
#print axioms nominal_exit_translation
#print axioms theta_cancellation
#print axioms nominal_cycle_identity
#print axioms plateau_multiplier_moves_intercept
#print axioms periodic_exit_equation
#print axioms entry_exit_budget_scaling

end ExitWindow