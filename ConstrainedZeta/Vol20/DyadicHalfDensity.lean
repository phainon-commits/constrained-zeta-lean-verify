import Std

namespace DyadicHalfDensity

structure Gap where
  length : Nat
  rise : Rat
  short : Bool
  allowance : Rat

def lengths : List Gap → Nat
  | [] => 0
  | g :: rest => g.length + lengths rest

def rises : List Gap → Rat
  | [] => 0
  | g :: rest => g.rise + rises rest

def allowances : List Gap → Rat
  | [] => 0
  | g :: rest => (if g.short then g.allowance else 0) + allowances rest

def gapValid (g : Gap) : Prop :=
  1 ≤ g.length ∧
  g.rise ≤ if g.short then g.allowance else 4 * ((g.length : Rat) - 1)

/-- Every gap provides its non-colliding length minus one step for the next bad point. -/
theorem budget_per_gap (g : Gap) (valid : gapValid g) :
    g.rise ≤ 4 * ((g.length : Rat) - 1) + (if g.short then g.allowance else 0) := by
  have hlen : (1 : Rat) ≤ g.length := by exact_mod_cast valid.1
  cases hg : g.short <;> simp [gapValid, hg] at valid ⊢
  · simpa only [Rat.add_zero] using valid.2
  · grind

/-- Finite accumulation of gap budgets. -/
theorem total_gap_budget (gaps : List Gap) (valid : ∀ g ∈ gaps, gapValid g) :
    rises gaps ≤ 4 * ((lengths gaps : Rat) - (gaps.length : Rat)) + allowances gaps := by
  induction gaps with
  | nil => simp [rises, lengths, allowances] <;> grind
  | cons g rest ih =>
    have g_valid : gapValid g := valid g (List.Mem.head _)
    have rest_valid : ∀ v ∈ rest, gapValid v :=
      fun v hv => valid v (List.Mem.tail g hv)
    have local_bound := budget_per_gap g g_valid
    have rest_bound := ih rest_valid
    simp [rises, lengths, allowances, List.length_cons, Rat.natCast_add]
    grind

/-- Endpoint budget written as four times the count preceding the last bad point. -/
theorem endpoint_profile (gaps : List Gap) (start finish : Nat) (initial final : Rat)
    (hlen : finish = start + lengths gaps)
    (hrise : final = initial + rises gaps)
    (valid : ∀ g ∈ gaps, gapValid g) :
    4 * ((gaps.length + 1 : Nat) : Rat) + final
      ≤ 4 * (finish : Rat) + (initial + 4 - 4 * (start : Rat)) + allowances gaps := by
  have total := total_gap_budget gaps valid
  rw [hlen, hrise]
  simp only [Rat.natCast_add, Rat.natCast_ofNat]
  grind

/-- The floor H(fin) ≥ 2 fin yields the half-density finite estimate. -/
theorem endpoint_half (gaps : List Gap) (start finish : Nat) (initial final : Rat)
    (hlen : finish = start + lengths gaps)
    (hrise : final = initial + rises gaps)
    (floor_bound : 2 * (finish : Rat) ≤ final)
    (valid : ∀ g ∈ gaps, gapValid g) :
    4 * ((gaps.length + 1 : Nat) : Rat)
      ≤ 2 * (finish : Rat) + (initial + 4 - 4 * (start : Rat)) + allowances gaps := by
  have h := endpoint_profile gaps start finish initial final hlen hrise valid
  grind

/-- A short disjoint block may replace its left denominator by a unit denominator. -/
theorem short_denominator_cross_mul (i k L : Nat) (hi : 1 ≤ i)
    (hk : k ≤ i + L) :
    k ≤ (1 + L) * i := by
  calc
    k ≤ i + L := hk
    _ ≤ i + L * i := Nat.add_le_add_left (Nat.le_mul_of_pos_right L (by omega)) i
    _ = (1 + L) * i := by simp [Nat.add_mul]

/-- Abel's identity for one step, with all signs exposed. -/
theorem abel_step (x y u v : Rat) :
    (y - x) * u = y * v - x * u + y * (u - v) := by
  grind

def variation : Rat → Rat → List (Rat × Rat) → Rat
  | _, _, [] => 0
  | x, u, (y, v) :: rest => (y-x)*u + variation y v rest

def weightLoss : Rat → List (Rat × Rat) → Rat
  | _, [] => 0
  | u, (y, v) :: rest => y*(u-v) + weightLoss v rest

def endpointProduct : Rat → Rat → List (Rat × Rat) → Rat
  | x, u, [] => x*u
  | _, _, (y, v) :: rest => endpointProduct y v rest

/-- Finite Abel summation; applying u_i=1/i is a separate analytic estimate. -/
theorem finite_abel (x u : Rat) (tail : List (Rat × Rat)) :
    variation x u tail = endpointProduct x u tail - x*u + weightLoss u tail := by
  induction tail generalizing x u with
  | nil => simp [variation, endpointProduct, weightLoss, Rat.sub_self, Rat.add_zero]
  | cons point rest ih =>
    rcases point with ⟨y, v⟩
    simp only [variation, endpointProduct, weightLoss]
    rw [ih y v, abel_step x y u v]
    grind

def saturatedGap : Gap := ⟨2, 4, false, 0⟩
def slippedGap : Gap := ⟨1, 2, false, 0⟩
def chargedShortGap : Gap := ⟨1, 2, true, 2⟩

/-- The sharp long-gap cost is attained on alternate bad indices. -/
theorem alternating_gap_saturates :
    gapValid saturatedGap ∧ saturatedGap.rise = 4 * ((saturatedGap.length : Rat) - 1) := by
  simp [gapValid, saturatedGap] <;> grind

/-- Omitting the minus-one reserve admits a false budget on consecutive bad indices. -/
theorem minus_one_negative_control :
    ¬ gapValid slippedGap ∧ slippedGap.rise ≤ 4 * (slippedGap.length : Rat) := by
  simp [gapValid, slippedGap] <;> grind

/-- A short gap can add height despite having no unoccupied integer index. -/
theorem allowance_negative_control :
    gapValid chargedShortGap ∧
      ¬ (chargedShortGap.rise ≤ 4 * ((chargedShortGap.length : Rat) - 1)) := by
  simp [gapValid, chargedShortGap] <;> grind

/-- No short allowance is needed when the short-gap growth is nonpositive. -/
theorem no_allowances (gaps : List Gap)
    (zero_short : ∀ g ∈ gaps, g.short = true → g.allowance = 0) :
    allowances gaps = 0 := by
  induction gaps with
  | nil => rfl
  | cons g rest ih =>
    have rest_zero : ∀ v ∈ rest, v.short = true → v.allowance = 0 :=
      fun v hv ht => zero_short v (List.Mem.tail g hv) ht
    have hrec := ih rest_zero
    cases hg : g.short
    · simp [allowances, hg, hrec, Rat.add_zero]
    · have hz := zero_short g (List.Mem.head _) hg
      simp [allowances, hg, hz, hrec, Rat.add_zero]

/-- Budget at the final bad point with no short-step remainder. -/
theorem endpoint_profile_no_allowance (gaps : List Gap) (start finish : Nat)
    (initial final : Rat)
    (hlen : finish = start + lengths gaps)
    (hrise : final = initial + rises gaps)
    (valid : ∀ g ∈ gaps, gapValid g)
    (zero_short : ∀ g ∈ gaps, g.short = true → g.allowance = 0) :
    4 * ((gaps.length + 1 : Nat) : Rat) + final
      ≤ 4 * (finish : Rat) + (initial + 4 - 4 * (start : Rat)) := by
  have profile := endpoint_profile gaps start finish initial final hlen hrise valid
  rw [no_allowances gaps zero_short, Rat.add_zero] at profile
  exact profile

/-- A floor term L (for instance (3/2) log₂ finish) is inherited by the good count. -/
theorem total_window_with_floor (gaps : List Gap) (start finish window : Nat)
    (initial final L floorLoss : Rat)
    (hlen : finish = start + lengths gaps)
    (hrise : final = initial + rises gaps)
    (valid : ∀ g ∈ gaps, gapValid g)
    (zero_short : ∀ g ∈ gaps, g.short = true → g.allowance = 0)
    (floor_bound : 2 * (finish : Rat) + L - floorLoss ≤ final) :
    4 * ((window : Rat) - ((gaps.length + 1 : Nat) : Rat))
      ≥ 4 * (window : Rat) - 2 * (finish : Rat) + L - floorLoss
        - initial - 4 + 4 * (start : Rat) := by
  have profile := endpoint_profile_no_allowance gaps start finish initial final
    hlen hrise valid zero_short
  grind

/-- A last-bad-point budget transfers to a later endpoint with bounded height gain. -/
theorem total_window_actual_profile (gaps : List Gap) (start finish window : Nat)
    (initial final endpoint slack : Rat)
    (hlen : finish = start + lengths gaps)
    (hrise : final = initial + rises gaps)
    (valid : ∀ g ∈ gaps, gapValid g)
    (zero_short : ∀ g ∈ gaps, g.short = true → g.allowance = 0)
    (transfer : endpoint - final ≤ 4 * ((window : Rat) - (finish : Rat)) + slack) :
    4 * ((window : Rat) - ((gaps.length + 1 : Nat) : Rat))
      ≥ endpoint - slack - initial - 4 + 4 * (start : Rat) := by
  have profile := endpoint_profile_no_allowance gaps start finish initial final
    hlen hrise valid zero_short
  grind

/-- The saved reserve for a positive height increase. -/
theorem positive_change_reserve (i j h_i h_j M : Rat)
    (charging : h_j - h_i ≤ 4*(j-i-M)) :
    M-1 ≤ j-i-1-(h_j-h_i)/4 := by
  grind [Rat.div_def]

/-- The large-multiplier case also yields slack from the linear floor and ceiling. -/
theorem large_multiplier_reserve (i j h_i h_j error : Rat)
    (floor_i : 2*i ≤ h_i)
    (ceiling_j : h_j ≤ 3*j + error)
    (growth : 6*h_i ≤ h_j) :
    h_j/24-error/3-1 ≤ j-i-1-(h_j-h_i)/4 := by
  grind [Rat.div_def]

/-- Finite arbitrary credits can telescope into the good-count surplus.
The caller supplies a credit coordinate, e.g. A times the logarithm of height. -/
inductive CreditChain : Rat → Rat → Rat → Rat → Prop where
  | nil (good credit : Rat) : CreditChain good good credit credit
  | step {good mid final credit midCredit finalCredit : Rat} :
      midCredit - credit ≤ mid - good →
      CreditChain mid final midCredit finalCredit →
      CreditChain good final credit finalCredit

theorem telescope_credit {good finish credit endpoint : Rat}
    (chain : CreditChain good finish credit endpoint) :
    endpoint - credit ≤ finish - good := by
  induction chain with
  | nil => grind
  | step h _ ih => grind

#print axioms budget_per_gap
#print axioms total_gap_budget
#print axioms endpoint_profile
#print axioms endpoint_half
#print axioms short_denominator_cross_mul
#print axioms abel_step
#print axioms finite_abel
#print axioms alternating_gap_saturates
#print axioms minus_one_negative_control
#print axioms allowance_negative_control

#print axioms no_allowances
#print axioms endpoint_profile_no_allowance
#print axioms total_window_with_floor
#print axioms total_window_actual_profile

#print axioms positive_change_reserve
#print axioms large_multiplier_reserve
#print axioms telescope_credit

end DyadicHalfDensity
