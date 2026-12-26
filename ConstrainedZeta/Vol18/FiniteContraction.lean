import Std

namespace FiniteContraction

/-- The sum of f on indices 0 through n-1. -/
def total (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => total f n + f n

theorem telescope_charges (potential charge cost : Nat → Rat) (n : Nat)
    (hstep : ∀ i, i < n → potential (i + 1) + cost i ≤ potential i + charge i) :
    potential n + total cost n ≤ potential 0 + total charge n := by
  induction n with
  | zero => grind [total]
  | succ n ih =>
    have previous := ih (fun i hi => hstep i (by omega))
    have next := hstep n (by omega)
    simp only [total] at *
    grind

/-- Finite geometric budget before dropping the final nonnegative term. -/
theorem discount_budget (rho : Rat) (value mass : Nat → Rat) (n : Nat)
    (hstep : ∀ i, i < n → value (i + 1) ≤ rho * value i + mass i) :
    (1 - rho) * total (fun i => value (i + 1)) n + rho * value n ≤
      rho * value 0 + total mass n := by
  induction n with
  | zero => simp [total, Rat.zero_add, Rat.add_zero]
  | succ n ih =>
    have previous := ih (fun i hi => hstep i (by omega))
    have next := hstep n (by omega)
    simp only [total] at *
    grind

theorem bound_sum_from_floor (value actual : Nat → Rat) (floor : Rat) (n : Nat)
    (hterm : ∀ i, i < n → actual i ≤ floor + value (i + 1)) :
    total actual n ≤ (n : Rat) * floor + total (fun i => value (i + 1)) n := by
  induction n with
  | zero => grind [total]
  | succ n ih =>
    have previous := ih (fun i hi => hterm i (by omega))
    have next := hterm n (by omega)
    simp only [total, Rat.natCast_add]
    grind

theorem exists_at_most_average (f : Nat → Rat) (bound : Rat) (n : Nat)
    (hn : 0 < n) (hsum : total f n ≤ (n : Rat) * bound) :
    ∃ i, i < n ∧ f i ≤ bound := by
  by_cases hexists : ∃ i, i < n ∧ f i ≤ bound
  · exact hexists
  · have hterm : ∀ i, i < n → bound < f i := by
      intro i hi
      by_cases hbad : f i ≤ bound
      · exact False.elim (hexists ⟨i, hi, hbad⟩)
      · grind
    have greater : ∀ m, 0 < m → m ≤ n → (m : Rat) * bound < total f m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        intro hpositive hm
        have last := hterm m (by omega)
        cases m with
        | zero => grind [total]
        | succ m =>
          have earlier := ih (by omega) (by omega)
          change (((m + 1) + 1 : Nat) : Rat) * bound <
            total f (m + 1) + f (m + 1)
          rw [Rat.natCast_add]
          grind
    have allGreater := greater n hn (Nat.le_refl n)
    exact False.elim ((Rat.not_lt.mpr hsum) allGreater)

/-- The estimate used at a bad block, stated without a field division. -/
theorem exists_halving_step
    (rho floor height : Rat) (value mass actual : Nat → Rat) (n : Nat)
    (hn : 0 < n) (hrho : 0 ≤ rho) (hless : rho < 1) (hend : 0 ≤ value n)
    (hstep : ∀ i, i < n → value (i + 1) ≤ rho * value i + mass i)
    (hterm : ∀ i, i < n → actual i ≤ floor + value (i + 1))
    (hbudget : rho * value 0 + total mass n ≤
      (1 - rho) * ((n : Rat) * (height / 2 - floor))) :
    ∃ i, i < n ∧ actual i ≤ height / 2 := by
  have hlast : 0 ≤ rho * value n := Rat.mul_nonneg hrho hend
  have hgeom := discount_budget rho value mass n hstep
  have hscale :
      (1 - rho) * total (fun i => value (i + 1)) n ≤
        (1 - rho) * ((n : Rat) * (height / 2 - floor)) := by grind
  have hpositive : 0 < 1 - rho := by grind
  have hsum :=
    Rat.le_of_mul_le_mul_left hscale hpositive
  apply exists_at_most_average actual (height / 2) n hn
  have hf := bound_sum_from_floor value actual floor n hterm
  grind [Rat.div_def]

/-- Additive envelope for the maximum in the height recursion. -/
def envelope (rho seed : Rat) (mass : Nat → Rat) : Nat → Rat
  | 0 => seed
  | n + 1 => rho * envelope rho seed mass n + rho * mass n

theorem envelope_nonnegative (rho seed : Rat) (mass : Nat → Rat) (n : Nat)
    (hrho : 0 ≤ rho) (hseed : 0 ≤ seed) (hmass : ∀ i, i < n → 0 ≤ mass i) :
    0 ≤ envelope rho seed mass n := by
  induction n with
  | zero => exact hseed
  | succ n ih =>
    exact Rat.add_nonneg
      (Rat.mul_nonneg hrho (ih (fun i hi => hmass i (by omega))))
      (Rat.mul_nonneg hrho (hmass n (by omega)))

theorem max_recursion_bounded
    (rho floor : Rat) (actual mass : Nat → Rat) (n : Nat)
    (hrho : 0 ≤ rho) (hless : rho ≤ 1) (hfloor : 0 ≤ floor)
    (hseed : 0 ≤ actual 0) (hmass : ∀ i, i < n → 0 ≤ mass i)
    (hstep : ∀ i, i < n →
      actual (i + 1) ≤ max floor (max (rho * actual i) (rho * mass i))) :
    actual n ≤ floor + envelope rho (actual 0) mass n := by
  induction n with
  | zero => grind [envelope]
  | succ n ih =>
    have hprev := ih (fun i hi => hmass i (by omega)) (fun i hi => hstep i (by omega))
    have hmassn : 0 ≤ rho * mass n := Rat.mul_nonneg hrho (hmass n (by omega))
    have henvn : 0 ≤ rho * envelope rho (actual 0) mass n :=
      Rat.mul_nonneg hrho (envelope_nonnegative rho (actual 0) mass n hrho hseed
        (fun i hi => hmass i (by omega)))
    have hfloorScaled : rho * floor ≤ floor := by
      simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hless hfloor
    have hscaled := Rat.mul_le_mul_of_nonneg_left hprev hrho
    rw [Rat.mul_add] at hscaled
    have hnext := hstep n (by omega)
    clear hstep hmass ih
    rw [envelope]
    grind

/-- J's finite step, with a fixed upper floor replacing the moving floor. -/
theorem halving_step_for_max_recursion
    (rho floor : Rat) (actual mass : Nat → Rat) (n : Nat)
    (hn : 0 < n) (hrho : 0 ≤ rho) (hless : rho < 1) (hfloor : 0 ≤ floor)
    (hseed : 0 ≤ actual 0) (hmass : ∀ i, i < n → 0 ≤ mass i)
    (hstep : ∀ i, i < n →
      actual (i + 1) ≤ max floor (max (rho * actual i) (rho * mass i)))
    (hbudget : rho * actual 0 + total (fun i => rho * mass i) n ≤
      (1 - rho) * ((n : Rat) * (actual 0 / 2 - floor))) :
    ∃ i, 0 < i ∧ i ≤ n ∧ actual i ≤ actual 0 / 2 := by
  have hnonneg := envelope_nonnegative rho (actual 0) mass n hrho hseed hmass
  have henv (i : Nat) (_ : i < n) :
      envelope rho (actual 0) mass (i + 1) ≤
        rho * envelope rho (actual 0) mass i + rho * mass i := by
    simp [envelope]
  have hactual (i : Nat) (hi : i < n) :
      actual (i + 1) ≤ floor + envelope rho (actual 0) mass (i + 1) :=
    max_recursion_bounded rho floor actual mass (i + 1) hrho (Rat.le_of_lt hless) hfloor
      hseed (fun l hl => hmass l (by omega)) (fun l hl => hstep l (by omega))
  obtain ⟨i, hi, hhalf⟩ :=
    exists_halving_step rho floor (actual 0) (envelope rho (actual 0) mass)
      (fun l => rho * mass l) (fun l => actual (l + 1)) n hn hrho hless hnonneg henv hactual
      (by simpa only [envelope] using hbudget)
  exact ⟨i + 1, by omega, by omega, hhalf⟩

#print axioms telescope_charges
#print axioms discount_budget
#print axioms bound_sum_from_floor
#print axioms exists_at_most_average
#print axioms exists_halving_step
#print axioms envelope_nonnegative
#print axioms max_recursion_bounded
#print axioms halving_step_for_max_recursion

end FiniteContraction
