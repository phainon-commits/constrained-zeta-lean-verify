import Std

namespace Crossing

def sumPrefix (u : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumPrefix u n + u n

/-- Shared record lengths and certified gaps telescope, before removing any fake groups. -/
theorem collapse_identity
    (start finish height slack : Nat → Rat)
    (h : ∀ n, start (n+1)-finish n = (height (n+1)-height n)/4 + slack n)
    (n : Nat) :
    start n-start 0 = (height n-height 0)/4 + sumPrefix slack n +
          sumPrefix (fun k => finish k-start k) n := by
  induction n with
  | zero => simp only [sumPrefix]; grind [Rat.div_def]
  | succ n ih =>
    simp only [sumPrefix]
    have hh := h n
    grind [Rat.div_def]

/-- Strip the shared initial term and compare a collapsed gap against the height caps. -/
theorem compressed_ratio
    (q old new left right e bound : Rat)
    (hq : 0 < q)
    (hLeft : left ≤ old/2+bound)
    (hRight : (q+1)*new ≤ (4*q)*(right+bound))
    (hGap : right-left ≤ (new-old)/4+e) :
    new ≤ q*old+4*q*(e+2*bound) := by
  have hh : right+bound ≤ old/2 + (new-old)/4 + e + 2*bound := by
    grind [Rat.div_def]
  have hq4 : 0 ≤ 4*q := by grind
  have hh' := Rat.mul_le_mul_of_nonneg_left hh hq4
  have eq : (4*q)*(old/2+(new-old)/4+e+2*bound) =
      q*old+q*new+4*q*(e+2*bound) := by grind [Rat.div_def]
  rw [eq] at hh'
  grind

/-- Terminal collapse forbids a large final record living entirely in fake groups. -/
theorem terminal_collapse (endFake endTrue recordFake recordTrue e bound : Rat)
    (hFake : recordFake/2-bound ≤ endFake)
    (hTrue : endTrue ≤ recordTrue/2+bound)
    (hCollapse : endFake-endTrue ≤ (recordFake-recordTrue)/4+e) :
    recordFake-recordTrue ≤ 4*(e+2*bound) := by
  grind [Rat.div_def]

/-- Separating one forced gap cost per true transition in the shared budget. -/
theorem merged_excess_budget (surplus costs interior discrepancy head tail shift : Rat)
    (hE : surplus = costs+interior+discrepancy+head+tail+shift)
    (hH : 0 ≤ head) (hT : 0 ≤ tail) (hI : 0 ≤ interior) (hD : 0 ≤ discrepancy) :
    costs ≤ surplus-shift := by
  grind

theorem one_gap_error (allGap spareGap fakeGap units margin : Rat)
    (h : allGap = margin*(units+1)+spareGap+fakeGap) :
    allGap = margin+(margin*units+spareGap+fakeGap) := by
  grind

/-- Induct an affine record recursion after translating its origin. -/
theorem affine_growth (q u b : Rat) (hQ : 0 ≤ q)
    (record : Nat → Rat) (base : record 0 ≤ u)
    (h : ∀ n, record (n+1) ≤ q*record n+(q-1)*b) (n : Nat) :
    record n+b ≤ q^n*(u+b) := by
  induction n with
  | zero => simpa using (show record 0+b ≤ u+b by grind)
  | succ n ih =>
    have hh := Rat.mul_le_mul_of_nonneg_left ih hQ
    have ha := h n
    rw [Rat.pow_succ]
    have eq : q*(q^n*(u+b)) = q^n*q*(u+b) := by grind
    rw [eq] at hh
    have hsum : q*(record n+b)=q*record n + q*b := by grind
    rw [hsum] at hh
    have he : q*record n+(q-1)*b+b=q*record n+q*b := by grind
    grind

/-- True downward speed is the needed input for threshold-band length. -/
theorem band_width (wHigh wLow high low dateHi dateLo loss : Rat)
    (hHigh : wHigh ≤ high) (hLow : low ≤ wLow)
    (hSpeed : high-low ≤ 2*(dateLo-dateHi)+loss) :
    (wHigh-wLow-loss)/2 ≤ dateLo-dateHi := by
  grind [Rat.div_def]

theorem peak_valley (u v speed c : Rat)
    (hV : 0 ≤ v) (hSpeed : speed ≤ 2*(u-v)) (hCost : c ≤ 2*v*speed) :
    c ≤ u^2-(2*v-u)^2 := by
  have hv : 0 ≤ 2*v := by grind
  have next := Rat.mul_le_mul_of_nonneg_left hSpeed hv
  have heq : 2*v*(2*(u-v)) = u^2-(2*v-u)^2 := by grind
  rw [heq] at next
  grind

#print axioms collapse_identity
#print axioms compressed_ratio
#print axioms terminal_collapse
#print axioms merged_excess_budget
#print axioms one_gap_error
#print axioms affine_growth
#print axioms band_width
#print axioms peak_valley

/-- Freezing every unit step freezes the entire finite interval. -/
theorem frozen_chain (height : Nat → Rat) (e d : Nat)
    (h : ∀ k, e ≤ k → k < e+d → height (k+1) ≤ height k) :
    height (e+d) ≤ height e := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := h (e+d) (by omega) (by omega)
    have hp := ih (fun k hk hk' => h k hk (by omega))
    have eq : e+(d+1) = e+d+1 := by omega
    rw [eq]
    grind

/-- A genuine refresh has a complete low-threshold certified good cell between its endpoints. -/
theorem separator_exists (height : Nat → Rat) (bad : Nat → Prop) (e d : Nat)
    (hHead : bad e) (hRefresh : height e < height (e+d))
    (hFreeze : ∀ k, e ≤ k → k < e+d → bad k → height (k+1) ≤ height k) :
    ∃ k, e < k ∧ k < e+d ∧ ¬ bad k := by
  classical
  by_cases hh : ∃ k, e ≤ k ∧ k < e+d ∧ ¬bad k
  · obtain ⟨k,hk,hk',hBad⟩ := hh
    have hNot : k ≠ e := by
      intro h
      subst k
      exact hBad hHead
    exact ⟨k, by omega, hk', hBad⟩
  · have hAll : ∀ k, e ≤ k → k < e+d → bad k := by
      intro k hk hk'
      by_cases hb : bad k
      · exact hb
      · exact False.elim (hh ⟨k,hk,hk',hb⟩)
    have hc := frozen_chain height e d (fun k hk hk' => hFreeze k hk hk' (hAll k hk hk'))
    grind

#print axioms frozen_chain
#print axioms separator_exists
end Crossing


