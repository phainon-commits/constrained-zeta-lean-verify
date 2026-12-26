import Std
import ConstrainedZeta.Common.InlineNat

/- Algebraic identities used by the merging-track estimates. The analytic
   reduction to these rational identities is given in the accompanying notes. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace MergingTrack

def positiveMoment (e first : Rat) : Nat → Rat
  | 0 => first
  | d + 1 => e - (d + 1 : Nat) * positiveMoment e first d

def negativeShift (m : Rat) : Nat → Rat
  | 0 => 1
  | d + 1 => -(m + (d + 1 : Nat)) * negativeShift m d

def ratFactorial : Nat → Rat
  | 0 => 1
  | n + 1 => (n + 1 : Nat) * ratFactorial n

theorem negativeShiftFactorial (m d : Nat) :
    negativeShift m d * ratFactorial m = (-1 : Rat) ^ d * ratFactorial (m + d) := by
  induction d with
  | zero =>
    simp only [negativeShift, Nat.add_zero, Rat.one_mul, Rat.pow_zero]
  | succ d ih =>
    change (-(m + ((d + 1 : Nat) : Rat)) * negativeShift m d) * ratFactorial m =
      (-1 : Rat) ^ (d + 1) * (((m + d + 1 : Nat) : Rat) * ratFactorial (m + d))
    rw [Rat.pow_succ]
    have cast : ((m + d + 1 : Nat) : Rat) = (m : Rat) + (d + 1 : Nat) := by
      simp only [Rat.natCast_add]
      grind
    rw [cast]
    grind

def widthMoment (e z B C0 : Rat) : Nat → Rat
  | 0 => C0
  | a + 1 => e * B - (z + (a : Nat) + 2) * widthMoment e z B C0 a

def momentPi (z : Rat) : Nat → Rat
  | 0 => 1
  | a + 1 => -(z + (a : Nat) + 2) * momentPi z a

def momentTheta (z : Rat) : Nat → Rat
  | 0 => 0
  | a + 1 => 1 - (z + (a : Nat) + 2) * momentTheta z a

theorem widthMomentDecomposition (e z B C0 : Rat) (a : Nat) :
    widthMoment e z B C0 a = momentPi z a * C0 + e * momentTheta z a * B := by
  induction a with
  | zero =>
    simp only [widthMoment, momentPi, momentTheta]
    grind
  | succ a ih =>
    simp only [widthMoment, momentPi, momentTheta, ih]
    grind

theorem momentRecurrence (e first : Rat) (d : Nat) :
    positiveMoment e first (d + 1) + (d + 1 : Nat) * positiveMoment e first d = e := by
  simp [positiveMoment]
  grind

theorem shiftedMomentRecurrence (e first : Rat) (m d : Nat) :
    positiveMoment e first (m + d + 1) -
        negativeShift m (d + 1) * positiveMoment e first m =
      e - (m + d + 1 : Nat) *
        (positiveMoment e first (m + d) - negativeShift m d * positiveMoment e first m) := by
  rw [positiveMoment, negativeShift]
  simp only [Rat.natCast_add]
  grind

theorem reducedMomentStep (e J Jnext R Jm m : Rat)
    (hJ : Jnext = e - m * J) :
    Jnext - (-m * R) * Jm = e - m * (J - R * Jm) := by
  grind

theorem shiftedMomentElimination (e m R A J Jm B Q : Rat)
    (he : e ≠ 0) (hm : m ≠ 0) (center : e * Q = -m * (A + Jm * B)) :
    (R * A + J * B) / e =
      -R * Q / m + (J - R * Jm) * B / e := by
  have left : (R * A + J * B) / e * e = R * A + J * B :=
    Rat.div_mul_cancel he
  have first : (-R * Q) / m * m = -R * Q := Rat.div_mul_cancel hm
  have second : ((J - R * Jm) * B) / e * e = (J - R * Jm) * B :=
    Rat.div_mul_cancel he
  have crossed :
      ((R * A + J * B) / e) * (e * m) =
        (-R * Q / m + (J - R * Jm) * B / e) * (e * m) := by
    calc
      _ = (R * A + J * B) * m := by grind
      _ = (-R * Q) * e + (J - R * Jm) * B * m := by grind
      _ = _ := by grind
  have diff : (((R * A + J * B) / e) -
      (-R * Q / m + (J - R * Jm) * B / e)) * (e * m) = 0 := by
    grind
  rcases Rat.mul_eq_zero.mp diff with hz | hz
  · grind
  · rcases Rat.mul_eq_zero.mp hz with hz | hz
    · exact False.elim (he hz)
    · exact False.elim (hm hz)

theorem boundaryLead (e D C0 C1 B : Rat)
    (step : C1 = e * B - (D + 2) * C0) :
    -C0 - C1 + e * B = (D + 1) * C0 := by
  grind

theorem complementaryLead (s0 s1 e0 e1 moving nu : Rat)
    (h0 : e0 = 1 - (s0 - nu) - s0 * moving)
    (h1 : e1 = 1 - (s1 - nu) - s1 * moving) :
    e1 - e0 = -(s1 - s0) * (1 + moving) := by
  grind

theorem movingUpperLead (s0 s1 e B nu : Rat) (h : s1 - s0 ≠ 0) :
    ((s1 - nu) - (s0 - nu)) / (s1 - s0) * (e * B) = e * B := by
  have eq : (s1 - nu) - (s0 - nu) = s1 - s0 := by grind
  rw [eq, Rat.div_def, Rat.mul_inv_cancel _ h, Rat.one_mul]

theorem negativeElimination (N Nder T Tder X B Y U : Rat)
    (hY : Y = Nder * X + Tder * B)
    (hU : N * U = N * X + T * B) :
    N * (Y - Nder * U) = (N * Tder - Nder * T) * B := by
  grind

theorem firstSubdiagonal (N Nder T Tder inverse : Rat)
    (hinv : N * inverse = 1) :
    N * (Tder - Nder * (inverse * T)) = N * Tder - Nder * T := by
  grind

def rowSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => rowSum f n + f n

def applyMatrix (A : Nat → Nat → Rat) (x : Nat → Rat) (i : Nat) : Rat :=
  rowSum (fun j => A i j * x j) (i + 1)

theorem rowSumAdd (f g : Nat → Rat) (n : Nat) :
    rowSum (fun j => f j + g j) n = rowSum f n + rowSum g n := by
  induction n with
  | zero => simp only [rowSum]; grind
  | succ n ih =>
    simp only [rowSum, ih]
    grind

theorem matrixActAdd (A : Nat → Nat → Rat) (x y : Nat → Rat) (i : Nat) :
    applyMatrix A (fun j => x j + y j) i = applyMatrix A x i + applyMatrix A y i := by
  unfold applyMatrix
  simp only [Rat.mul_add]
  exact rowSumAdd _ _ _

theorem finiteTriangularElimination (N Ninv T Nder Tder : Nat → Nat → Rat)
    (inverse : ∀ x : Nat → Rat, applyMatrix Ninv (applyMatrix N x) = x)
    (x b : Nat → Rat) (i : Nat) :
    applyMatrix Nder x i + applyMatrix Tder b i -
        applyMatrix Nder
          (applyMatrix Ninv (fun j => applyMatrix N x j + applyMatrix T b j)) i =
      applyMatrix Tder b i - applyMatrix Nder (applyMatrix Ninv (applyMatrix T b)) i := by
  have split :
      applyMatrix Ninv (fun j => applyMatrix N x j + applyMatrix T b j) =
        (fun j => x j + applyMatrix Ninv (applyMatrix T b) j) := by
    funext j
    rw [matrixActAdd, inverse]
  rw [split, matrixActAdd]
  grind

theorem rowSumZero (f : Nat → Rat) (n : Nat) (h : ∀ k < n, f k = 0) :
    rowSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowSum, ih (fun k hk => h k (by omega)), h n (by omega)]
    grind

def LowerTriangular (A : Nat → Nat → Rat) : Prop :=
  ∀ i j : Nat, i < j → A i j = 0

def composeEntry (A B : Nat → Nat → Rat) (i j : Nat) : Rat :=
  rowSum (fun k => A i k * B k j) (i + 1)

theorem composeLower (A B : Nat → Nat → Rat) (hB : LowerTriangular B) :
    LowerTriangular (composeEntry A B) := by
  intro i j hij
  apply rowSumZero
  intro k hk
  rw [hB k j (by omega)]
  simp

theorem composeDiagonal (A B : Nat → Nat → Rat) (hB : LowerTriangular B) (j : Nat) :
    composeEntry A B j j = A j j * B j j := by
  unfold composeEntry
  rw [rowSum, rowSumZero (fun k => A j k * B k j) j]
  · grind
  · intro k hk
    simp [hB k j hk]

theorem composeFirstShift (A B : Nat → Nat → Rat) (hB : LowerTriangular B) (j : Nat)
    (diag : A (j + 1) (j + 1) = 0) :
    composeEntry A B (j + 1) j = A (j + 1) j * B j j := by
  unfold composeEntry
  rw [rowSum, rowSum, rowSumZero (fun k => A (j + 1) k * B k j) j, diag]
  · grind
  · intro k hk
    simp [hB k j hk]

theorem firstShiftAfterElimination (Ninv T Nder Tder : Nat → Nat → Rat)
    (hT : LowerTriangular T) (j : Nat) (diag : Nder (j + 1) (j + 1) = 0) :
    Tder (j + 1) j - composeEntry Nder (composeEntry Ninv T) (j + 1) j =
      Tder (j + 1) j - Nder (j + 1) j * (Ninv j j * T j j) := by
  rw [composeFirstShift _ _ (composeLower _ _ hT) _ diag, composeDiagonal _ _ hT]

theorem shiftedEulerFactor (D addOrder baseOrder : Rat) :
    D + (baseOrder + addOrder) = (D + addOrder) + baseOrder := by
  grind

theorem cancelWidthSymbol (z q R V S : Rat)
    (h : V = -(R + S) / (z + q + 1))
    (hn : z + q + 1 ≠ 0) :
    (z + q + 1) * V + S + R = 0 := by
  have product : -(R + S) / (z + q + 1) * (z + q + 1) = -(R + S) :=
    Rat.div_mul_cancel hn
  grind

def chainDenominator (z : Rat) : List Nat → Rat
  | [] => 1
  | q :: rest => (z + q + 1) * chainDenominator z rest

theorem chainElsewhere (q : Nat) (rows : List Nat) (h : q ∉ rows) :
    chainDenominator (-(q : Rat) - 1) rows ≠ 0 := by
  induction rows with
  | nil =>
    change (1 : Rat) ≠ 0
    grind
  | cons r rows ih =>
    have head : q ≠ r := fun eq => h (by simp [eq])
    have tail : q ∉ rows := fun hh => h (by simp [hh])
    rw [chainDenominator]
    intro hz
    rcases Rat.mul_eq_zero.mp hz with hz | hz
    · have castEq : (q : Rat) = (r : Rat) := by grind
      apply head
      exact_mod_cast castEq
    · exact ih tail hz

theorem simpleChainDenominator (q : Nat) (rows : List Nat)
    (h : rows.Nodup) (hq : q ∈ rows) :
    ∃ other : List Nat, q ∉ other ∧
      ∀ z : Rat, chainDenominator z rows = (z + q + 1) * chainDenominator z other := by
  induction rows with
  | nil => simp at hq
  | cons r rows ih =>
    have nd := List.nodup_cons.mp h
    by_cases eq : q = r
    · subst r
      exact ⟨rows, nd.1, fun _ => rfl⟩
    · obtain ⟨other, hother, id⟩ := ih nd.2 (by simpa [eq] using hq)
      refine ⟨r :: other, by simp [eq, hother], ?_⟩
      intro z
      rw [chainDenominator, id, chainDenominator]
      grind

theorem simpleChainFactorAtPole (q : Nat) (rows : List Nat)
    (h : rows.Nodup) (hq : q ∈ rows) :
    ∃ other : List Nat, chainDenominator (-(q : Rat) - 1) other ≠ 0 ∧
      ∀ z : Rat, chainDenominator z rows = (z + q + 1) * chainDenominator z other := by
  obtain ⟨other, missing, factorization⟩ := simpleChainDenominator q rows h hq
  exact ⟨other, chainElsewhere q other missing, factorization⟩

def balanceDenominator (a : Rat) : Rat := 2 + 3 * a

def kExponent (a : Rat) : Rat := 4 * a / balanceDenominator a

def rateExponent (a : Rat) : Rat := 2 + 6 * a / balanceDenominator a

theorem exponentDenominatorPositive (a : Rat) (ha : 0 ≤ a) :
    0 < balanceDenominator a := by
  unfold balanceDenominator
  grind

theorem exponentBalance (a : Rat) (ha : 0 ≤ a) :
    (2 + 3 * a) * kExponent a = 4 * a ∧
      kExponent a = a * (2 - (3 / 2 : Rat) * kExponent a) := by
  have h := exponentDenominatorPositive a ha
  have eq : kExponent a * balanceDenominator a = 4 * a := by
    unfold kExponent
    exact Rat.div_mul_cancel (by grind)
  unfold balanceDenominator at eq
  grind

theorem uniqueExponentBalance (a k : Rat) (ha : 0 ≤ a)
    (hk : k = a * (2 - (3 / 2 : Rat) * k)) :
    k = kExponent a := by
  have hp := exponentDenominatorPositive a ha
  have ⟨balance, _⟩ := exponentBalance a ha
  have hcross : balanceDenominator a * (k - kExponent a) = 0 := by
    unfold balanceDenominator
    grind
  rcases Rat.mul_eq_zero.mp hcross with h | h
  · grind
  · grind

theorem rateFromK (a : Rat) :
    rateExponent a = 2 + (3 / 2 : Rat) * kExponent a := by
  unfold rateExponent kExponent
  simp only [Rat.div_def]
  grind

theorem kBelowThreshold (a : Rat) (ha : 0 ≤ a) :
    kExponent a < (2 / 3 : Rat) ↔ a < (2 / 3 : Rat) := by
  have h := exponentDenominatorPositive a ha
  unfold kExponent
  rw [Rat.div_lt_iff h]
  unfold balanceDenominator
  grind

theorem rateBelowThree (a : Rat) (ha : 0 ≤ a) :
    rateExponent a < 3 ↔ a < (2 / 3 : Rat) := by
  rw [rateFromK, ← kBelowThreshold a ha]
  grind

theorem rateEqualThree (a : Rat) (ha : 0 ≤ a) :
    rateExponent a = 3 ↔ a = (2 / 3 : Rat) := by
  obtain ⟨balance, _⟩ := exponentBalance a ha
  rw [rateFromK]
  constructor
  · intro h
    have hk : kExponent a = (2 / 3 : Rat) := by grind
    rw [hk] at balance
    grind
  · intro h
    rw [h] at balance ⊢
    grind

theorem rateAboveThree (a : Rat) (ha : 0 ≤ a) :
    3 < rateExponent a ↔ (2 / 3 : Rat) < a := by
  have hlt := rateBelowThree a ha
  have heq := rateEqualThree a ha
  grind

theorem subcriticalScales (a : Rat) (ha : 0 < a) (hc : a < (2 / 3 : Rat)) :
    0 < kExponent a ∧ (5 / 2 : Rat) * kExponent a < 2 ∧
      (3 / 2 : Rat) * kExponent a - 2 < -1 := by
  have hn := Rat.le_of_lt ha
  have hbelow := (kBelowThreshold a hn).mpr hc
  have hpos : 0 < kExponent a := by
    unfold kExponent
    apply (Rat.lt_div_iff (exponentDenominatorPositive a hn)).mpr
    grind
  grind

def logKExponent (a beta : Rat) : Rat := 2 * beta / balanceDenominator a

theorem logBalance (a beta : Rat) (ha : 0 ≤ a) :
    (2 + 3 * a) * logKExponent a beta = 2 * beta ∧
      (3 / 2 : Rat) * logKExponent a beta = 3 * beta / balanceDenominator a := by
  have h := exponentDenominatorPositive a ha
  have eq : logKExponent a beta * balanceDenominator a = 2 * beta := by
    unfold logKExponent
    exact Rat.div_mul_cancel (by grind)
  unfold balanceDenominator at eq
  constructor
  · grind
  · unfold logKExponent
    simp only [Rat.div_def]
    grind

theorem criticalLogExponent (beta : Rat) :
    (3 / 2 : Rat) * logKExponent (2 / 3 : Rat) beta = 3 * beta / 4 := by
  have ha : (0 : Rat) ≤ 2 / 3 := by grind
  have hden : balanceDenominator (2 / 3 : Rat) = 4 := by unfold balanceDenominator; grind
  rw [(logBalance (2 / 3) beta ha).2, hden]

theorem fractionExponentBalance (p q : Rat) (hq : q ≠ 0) :
    q * balanceDenominator (p / q) = 2 * q + 3 * p := by
  have h : p / q * q = p := Rat.div_mul_cancel hq
  unfold balanceDenominator
  grind

theorem fractionRate (p q : Rat) (hq : 0 < q) (hp : 0 ≤ p) :
    rateExponent (p / q) =
      (2 * (2 * q + 3 * p) + 6 * p) / (2 * q + 3 * p) := by
  have hqn : q ≠ 0 := by grind
  have base : p / q * q = p := Rat.div_mul_cancel hqn
  have ha : 0 ≤ p / q := by
    apply Rat.le_of_mul_le_mul_right _ hq
    simpa [base] using hp
  have hd : balanceDenominator (p / q) ≠ 0 := by
    have h := exponentDenominatorPositive (p / q) ha
    grind
  have hn : 2 * q + 3 * p ≠ 0 := by grind
  have scale := fractionExponentBalance p q hqn
  have left : (6 * (p / q) / balanceDenominator (p / q)) *
      balanceDenominator (p / q) = 6 * (p / q) := Rat.div_mul_cancel hd
  have right : (2 * (2 * q + 3 * p) + 6 * p) / (2 * q + 3 * p) *
      (2 * q + 3 * p) = 2 * (2 * q + 3 * p) + 6 * p := Rat.div_mul_cancel hn
  unfold rateExponent
  have cross : (2 + 6 * (p / q) / balanceDenominator (p / q)) *
      (2 * q + 3 * p) = 2 * (2 * q + 3 * p) + 6 * p := by
    calc
      _ = 2 * (2 * q + 3 * p) +
          ((6 * (p / q) / balanceDenominator (p / q)) * balanceDenominator (p / q)) * q := by
            grind
      _ = _ := by grind
  have zero : ((2 + 6 * (p / q) / balanceDenominator (p / q)) -
      (2 * (2 * q + 3 * p) + 6 * p) / (2 * q + 3 * p)) * (2 * q + 3 * p) = 0 := by
    grind
  rcases Rat.mul_eq_zero.mp zero with h | h
  · grind
  · exact False.elim (hn h)

def exponentCircuit (p q : Nat) : Bool × Bool × Bool :=
  let denominator := 2 * q + 3 * p
  let kNumerator := 4 * p
  let rateNumerator := 2 * denominator + 6 * p
  (Nat.ble (3 * kNumerator + 1) (2 * denominator),
   rateNumerator == 3 * denominator,
   Nat.ble (3 * denominator + 1) rateNumerator)

open OAI.NumberTheory.Beal.Tactic.InlineNat

noncomputable def exponentCircuitInline : Nat → Nat → Bool × Bool × Bool :=
  inline_nat [] exponentCircuit

theorem exponentCircuitDefeq : exponentCircuitInline = exponentCircuit := by
  inline_nat_rfl

theorem belowEndpoint : exponentCircuitInline 1 2 = (true, false, false) := rfl
theorem criticalEndpoint : exponentCircuitInline 2 3 = (false, true, false) := rfl
theorem aboveEndpoint : exponentCircuitInline 3 4 = (false, false, true) := rfl

end MergingTrack

#print axioms MergingTrack.negativeShiftFactorial
#print axioms MergingTrack.widthMomentDecomposition
#print axioms MergingTrack.momentRecurrence
#print axioms MergingTrack.shiftedMomentRecurrence
#print axioms MergingTrack.reducedMomentStep
#print axioms MergingTrack.shiftedMomentElimination
#print axioms MergingTrack.boundaryLead
#print axioms MergingTrack.complementaryLead
#print axioms MergingTrack.movingUpperLead
#print axioms MergingTrack.negativeElimination
#print axioms MergingTrack.firstSubdiagonal
#print axioms MergingTrack.rowSumAdd
#print axioms MergingTrack.matrixActAdd
#print axioms MergingTrack.finiteTriangularElimination
#print axioms MergingTrack.rowSumZero
#print axioms MergingTrack.composeLower
#print axioms MergingTrack.composeDiagonal
#print axioms MergingTrack.composeFirstShift
#print axioms MergingTrack.firstShiftAfterElimination
#print axioms MergingTrack.shiftedEulerFactor
#print axioms MergingTrack.cancelWidthSymbol
#print axioms MergingTrack.chainElsewhere
#print axioms MergingTrack.simpleChainDenominator
#print axioms MergingTrack.simpleChainFactorAtPole
#print axioms MergingTrack.exponentDenominatorPositive
#print axioms MergingTrack.exponentBalance
#print axioms MergingTrack.uniqueExponentBalance
#print axioms MergingTrack.rateFromK
#print axioms MergingTrack.kBelowThreshold
#print axioms MergingTrack.rateBelowThree
#print axioms MergingTrack.rateEqualThree
#print axioms MergingTrack.rateAboveThree
#print axioms MergingTrack.subcriticalScales
#print axioms MergingTrack.logBalance
#print axioms MergingTrack.criticalLogExponent
#print axioms MergingTrack.fractionExponentBalance
#print axioms MergingTrack.fractionRate
#print axioms MergingTrack.exponentCircuitDefeq
#print axioms MergingTrack.belowEndpoint
#print axioms MergingTrack.criticalEndpoint
#print axioms MergingTrack.aboveEndpoint
