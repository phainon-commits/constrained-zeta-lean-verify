import Std

/- Integer-only witness for the mesh of Chapter B.
   Parameter g is the reciprocal mesh width.  P denotes p+1.
   The target is A / i² where A = K n³ g². -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Drift
def square (x : Nat) := x*x
def target (K n g : Nat) := K*n*square n*square g
def oddAt (a i : Nat) : Nat := 2*(a/(2*square i))+1

def nearest (a i q : Nat) : Bool :=
  let b := square i
  (Nat.ble (q*b) (a+b)) && (Nat.ble a ((q+1)*b))
def bracket (a i q : Nat) : Bool :=
  (Nat.ble (square (2*i-1)*q) (4*a)) &&
  (Nat.ble (4*a) (square (2*i+1)*q))
def proper (K n q : Nat) : Bool :=
  (Nat.ble 2 q) && (q%2 == 1) &&
  (Nat.ble (K*n) (36*q))

def point (K n g i q : Nat) : Bool :=
  let a := target K n g
  (nearest a i q) && (bracket a i q) && (proper K n q) &&
  (bif Nat.ble (5*n*g) i then true else Nat.ble ((oddAt a (i+1))+1) q)

def sample (K n g i : Nat) : Bool :=
  let a := target K n g
  let q := oddAt a i
  point K n g i q

-- D levels cover 2^D consecutive points, indexed from 1.
def block (test : Nat → Bool) (d start : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun i => test (i+1))
    (fun _ recFn j => recFn (2*j) && recFn (2*j+1)) d start
def sweep (test : Nat → Bool) (d : Nat) : Bool :=
  block test d 0 && block test d 1 && block test d 2 &&
  block test d 3 && block test d 4

def run (checker : Nat → Nat → Nat → Nat → Bool) (d : Nat) : Bool :=
  sweep (checker 65536 (2^(d-4)) 16) d

end Drift

namespace Drift

private theorem square_mono {i j : Nat} (h : i ≤ j) : square i ≤ square j :=
  Nat.mul_le_mul h h

private theorem divisor_pos {i : Nat} (hi : 0 < i) : 0 < 2 * square i := by
  exact Nat.mul_pos (by decide) (Nat.mul_pos hi hi)

private theorem floor_lower {a i : Nat} (hi : 0 < i) :
    (a / (2 * square i)) * (2 * square i) ≤ a :=
  (Nat.le_div_iff_mul_le (divisor_pos hi)).mp (Nat.le_refl _)

private theorem floor_upper {a i : Nat} (hi : 0 < i) :
    a < (a / (2 * square i) + 1) * (2 * square i) :=
  (Nat.div_lt_iff_lt_mul (divisor_pos hi)).mp (Nat.lt_succ_self _)

private theorem mesh_floor_large {K n g i : Nat} (hK : 1024 * g ≤ K)
    (hi : 0 < i) (hmax : i ≤ 5 * n * g) :
    2 * i ≤ target K n g / (2 * square i) := by
  apply (Nat.le_div_iff_mul_le (divisor_pos hi)).mpr
  have hm : i ≤ 5 * (n * g) := by grind
  calc
    (2 * i) * (2 * square i) = 4 * (i * i * i) := by grind [square]
    _ ≤ 4 * ((5 * (n * g)) * (5 * (n * g)) * (5 * (n * g))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm)
    _ = 500 * (n * n * n * g * g * g) := by grind
    _ ≤ 1024 * (n * n * n * g * g * g) := Nat.mul_le_mul_right _ (by decide)
    _ = target (1024 * g) n g := by grind [target, square]
    _ ≤ target K n g :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK))

private theorem odd_bounds {a i : Nat} (hi : 0 < i) :
    (oddAt a i - 1) * square i ≤ a ∧ a < (oddAt a i + 1) * square i := by
  constructor
  · have h : oddAt a i - 1 = (a / (2 * square i)) * 2 := by unfold oddAt; omega
    rw [h, Nat.mul_assoc]
    exact floor_lower hi
  · have h : oddAt a i + 1 = (a / (2 * square i) + 1) * 2 := by unfold oddAt; omega
    rw [h, Nat.mul_assoc]
    exact floor_upper hi

private theorem nearest_true {a i : Nat} (hi : 0 < i) :
    nearest a i (oddAt a i) = true := by
  simp only [nearest, Bool.and_eq_true, Nat.ble_eq]
  have ⟨low, high⟩ := odd_bounds (a := a) hi
  constructor
  · have h : oddAt a i = (oddAt a i - 1) + 1 := by unfold oddAt; omega
    rw [h, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right low _
  · exact Nat.le_of_lt high

private theorem bracket_true {a i : Nat} (hi : 0 < i)
    (hfloor : 2 * i ≤ a / (2 * square i)) : bracket a i (oddAt a i) = true := by
  let q := oddAt a i
  change bracket a i q = true
  have hq : 2 * i ≤ q := by unfold q oddAt; omega
  have hq1 : q - 1 + 1 = q := by omega
  have ⟨hlow, hhigh⟩ := odd_bounds (a := a) hi
  change (q - 1) * square i ≤ a at hlow
  change a < (q + 1) * square i at hhigh
  have hminus : square (2*i-1) + (4*i-1) = 4 * square i := by
    have h1 : 2*i-1 = 2*(i-1)+1 := by omega
    have h2 : 4*i-1 = 4*(i-1)+3 := by omega
    have h3 : i = (i-1)+1 := by omega
    rw [h1,h2]
    grind [square]
  have hplus : square (2*i+1) = 4 * square i + (4*i+1) := by grind [square]
  have testLow : 4 * square i ≤ (4*i-1) * q := calc
    4 * square i = (2*i) * (2*i) := by grind [square]
    _ ≤ (4*i-1) * q := Nat.mul_le_mul (by omega) hq
  have testHigh : 4 * square i ≤ (4*i+1) * q := calc
    4 * square i = (2*i) * (2*i) := by grind [square]
    _ ≤ (4*i+1) * q := Nat.mul_le_mul (by omega) hq
  simp only [bracket, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · have h1 : square (2*i-1) * q + (4*i-1) * q = (4 * square i) * q := by
      rw [← Nat.add_mul, hminus]
    have h2 : 4 * ((q-1) * square i) + 4 * square i = (4 * square i) * q := by
      grind
    have h3 := Nat.mul_le_mul_left 4 hlow
    omega
  · calc
      4 * a ≤ 4 * ((q+1) * square i) := Nat.mul_le_mul_left _ (Nat.le_of_lt hhigh)
      _ = 4 * square i * q + 4 * square i := by grind
      _ ≤ 4 * square i * q + (4*i+1)*q := Nat.add_le_add_left testHigh _
      _ = square (2*i+1) * q := by rw [hplus]; exact (Nat.add_mul ..).symm

private theorem proper_true {K n g i : Nat} (hi : 0 < i) (hmax : i ≤ 5 * n * g)
    (hfloor : 2 * i ≤ target K n g / (2 * square i)) :
    proper K n (oddAt (target K n g) i) = true := by
  let q := oddAt (target K n g) i
  change proper K n q = true
  have hq : 5 ≤ q := by unfold q oddAt; omega
  have parity : q % 2 = 1 := by unfold q oddAt; omega
  have hhigh := (odd_bounds (a := target K n g) hi).2
  change target K n g < (q+1) * square i at hhigh
  have hi2 : square i ≤ 25 * square (n*g) := calc
    square i ≤ square (5*(n*g)) := square_mono (by grind)
    _ = 25 * square (n*g) := by grind [square]
  have kn : K*n < 25*(q+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := square (n*g))
    calc
      (K*n) * square (n*g) = target K n g := by grind [target, square]
      _ < (q+1) * square i := hhigh
      _ ≤ (q+1) * (25 * square (n*g)) := Nat.mul_le_mul_left _ hi2
      _ = (25*(q+1)) * square (n*g) := by grind
  simp only [proper, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq]
  omega

private theorem consecutive_odd {a i : Nat} (hi : 0 < i)
    (hfloor : 2*(i+1) ≤ a / (2 * square (i+1))) :
    oddAt a (i+1) + 1 ≤ oddAt a i := by
  let m := a / (2 * square (i+1))
  have hmi : i ≤ m := by change 2*(i+1) ≤ m at hfloor; omega
  have hi2 : square i ≤ m * (2*i+1) := calc
    square i = i * i := rfl
    _ ≤ m * (2*i+1) := Nat.mul_le_mul hmi (by omega)
  have hcalc : (m+1) * square i ≤ m * square (i+1) := calc
    (m+1) * square i = m * square i + square i := by grind
    _ ≤ m * square i + m * (2*i+1) := Nat.add_le_add_left hi2 _
    _ = m * square (i+1) := by grind [square]
  have hnew : m+1 ≤ a / (2 * square i) := by
    apply (Nat.le_div_iff_mul_le (divisor_pos hi)).mpr
    calc
      (m+1) * (2 * square i) = 2 * ((m+1) * square i) := by grind
      _ ≤ 2 * (m * square (i+1)) := Nat.mul_le_mul_left _ hcalc
      _ = m * (2 * square (i+1)) := by grind
      _ ≤ a := floor_lower (by omega)
  unfold oddAt
  change 2*m + 1 + 1 ≤ 2 * (a / (2 * square i)) + 1
  omega

/-- All rows selected by the integer mesh witness satisfy every checked bound. -/
theorem sample_all (K n g i : Nat) (hK : 1024*g ≤ K) (hi : 1 ≤ i)
    (hmax : i ≤ 5*n*g) : sample K n g i = true := by
  have hpos : 0 < i := by omega
  have hfloor := mesh_floor_large hK hpos hmax
  dsimp only [sample, point]
  rw [nearest_true hpos, bracket_true hpos hfloor, proper_true hpos hmax hfloor]
  simp only [Bool.true_and]
  cases hh : (5*n*g).ble i with
  | true => simp
  | false =>
    have hnot : ¬ 5*n*g ≤ i := by
      intro hx
      have htrue : (5*n*g).ble i = true := Nat.ble_eq.mpr hx
      simp [hh] at htrue
    have hnext : i+1 ≤ 5*n*g := by omega
    have hnew := mesh_floor_large hK (i := i+1) (by omega) hnext
    simp [Nat.ble_eq, consecutive_odd hpos hnew]

private theorem block_all (test : Nat → Bool) (d start : Nat)
    (rows : ∀ i, start * 2^d < i → i ≤ (start+1) * 2^d → test i = true) :
    block test d start = true := by
  induction d generalizing start with
  | zero =>
    change test (start+1) = true
    exact rows _ (by simp) (by simp)
  | succ d ih =>
    change (block test d (2*start) && block test d (2*start+1)) = true
    rw [Bool.and_eq_true]
    constructor
    · apply ih
      intro i hlo hhi
      apply rows i
      · rw [Nat.pow_succ]
        have he : start * (2^d * 2) = (2*start) * 2^d := by grind
        rwa [he]
      · rw [Nat.pow_succ]
        apply Nat.le_trans hhi
        rw [show (start+1) * (2^d * 2) = (2*start+2) * 2^d by grind]
        exact Nat.mul_le_mul_right _ (by omega)
    · apply ih
      intro i hlo hhi
      apply rows i
      · rw [Nat.pow_succ]
        rw [show start * (2^d * 2) = (2*start) * 2^d by grind]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hlo
      · rw [Nat.pow_succ]
        rwa [show (start+1) * (2^d * 2) = (2*start+1+1) * 2^d by grind]

private theorem sweep_all (test : Nat → Bool) (d : Nat)
    (rows : ∀ i, 0 < i → i ≤ 5 * 2^d → test i = true) : sweep test d = true := by
  have valid (start : Nat) (h : start ≤ 4) : block test d start = true := by
    apply block_all
    intro i hlo hhi
    apply rows i (Nat.lt_of_le_of_lt (Nat.zero_le _) hlo)
    exact Nat.le_trans hhi (Nat.mul_le_mul_right _ (by omega))
  simp [sweep, valid 0 (by decide), valid 1 (by decide), valid 2 (by decide),
    valid 3 (by decide), valid 4 (by decide)]

/-- Every depth covered by the benchmark satisfies the sweep without enumeration. -/
theorem run_sample_all (d : Nat) (hd : 4 ≤ d) : run sample d = true := by
  unfold run
  apply sweep_all
  intro i hi hmax
  have hpow : 2^(d-4) * 16 = 2^d := by
    have h : d-4+4 = d := by omega
    calc
      2^(d-4) * 16 = 2^(d-4+4) := (Nat.pow_add 2 (d-4) 4).symm
      _ = 2^d := by rw [h]
  apply sample_all _ _ _ _ (by decide) (by omega)
  rwa [Nat.mul_assoc, hpow]

#print axioms sample_all
#print axioms run_sample_all

end Drift
