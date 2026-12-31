import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A finite contraction and a one-sided sampling estimate only.
   No zeta theorem is imported or asserted. -/
namespace DyadicCheck
open Finset

variable {ι : Type} [Fintype ι]

def step (A : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * v j

def evolve (A : ι → ι → ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | k + 1 => step A (evolve A v k)

theorem mass_preserved (A : ι → ι → ℝ) (v : ι → ℝ)
    (hc : ∀ j, ∑ i, A i j = 1) :
    ∑ i, step A v i = ∑ i, v i := by
  unfold step
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul, hc j, one_mul]

theorem one_step (A : ι → ι → ℝ) (c : ℝ)
    (half : ∑ _i : ι, c = 1/2)
    (hr : ∀ i, ∑ j, A i j = 1) (low : ∀ i j, c ≤ A i j)
    (v : ι → ℝ) (zero : ∑ j, v j = 0) (B : ℝ)
    (bound : ∀ j, v j ≤ B) (i : ι) : step A v i ≤ B / 2 := by
  calc
    step A v i = ∑ j, (A i j - c) * v j := by
      unfold step
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]
    _ ≤ ∑ j, (A i j - c) * B :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (sub_nonneg.mpr (low i j))
    _ = B / 2 := by rw [← sum_mul, sum_sub_distrib, hr, half]; ring

theorem contraction (A : ι → ι → ℝ) (c : ℝ)
    (half : ∑ _i : ι, c = 1/2)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1)
    (low : ∀ i j, c ≤ A i j) (v : ι → ℝ)
    (zero : ∑ j, v j = 0) (B : ℝ) (bound : ∀ j, v j ≤ B)
    (k : ℕ) :
    (∑ i, evolve A v k i = 0) ∧ ∀ i, evolve A v k i ≤ B * (1/2 : ℝ)^k := by
  induction k with
  | zero => simpa [evolve] using And.intro zero bound
  | succ k ih =>
    constructor
    · exact (mass_preserved A _ hc).trans ih.1
    · intro i
      rw [evolve, pow_succ, ← mul_assoc]
      rw [mul_one_div]
      exact one_step A c half hr low _ ih.1 _ ih.2 i

theorem sample_transfer {J : Type} [Fintype J]
    (A : ι → ι → ℝ) (c : ℝ)
    (half : ∑ _i : ι, c = 1/2)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1)
    (low : ∀ i j, c ≤ A i j)
    (v : ι → ℝ) (zero : ∑ j, v j = 0) (B : ℝ) (bound : ∀ j, v j ≤ B)
    (k : ℕ) (i : ι) (weights samples : J → ℝ)
    (hw : ∀ j, 0 ≤ weights j) (hs : ∀ j, samples j ≤ 0)
    (target tail : ℝ)
    (bridge : target ≤ (∑ j, weights j * samples j) + evolve A v k i + tail) :
    target ≤ B * (1/2 : ℝ)^k + tail := by
  have h : ∑ j, weights j * samples j ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hs j)
  have hb := (contraction A c half hr hc low v zero B bound k).2 i
  linarith

#print axioms mass_preserved
#print axioms one_step
#print axioms contraction
#print axioms sample_transfer

-- a n is the coefficient at n+1. The generating sum therefore starts at r^0.
def pref (a : ℕ → ℝ) (N : ℕ) := ∑ n ∈ range N, a n
def inc (a : ℕ → ℝ) (n : ℕ) := pref a (n+1)
def rows : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, a => a
  | k+1, a => rows k (inc a)

def weighted (r : ℝ) (a w : ℕ → ℝ) (N : ℕ) :=
  ∑ n ∈ range N, r^n * w n * a n

def edge (r : ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | k+1, a => (1-r) * edge r w N k (inc a) + r^N * w (k+1) N * pref a N

theorem partial_summation (r : ℝ) (a u v : ℕ → ℝ)
    (shift : ∀ n, u n - r * u (n+1) = (1-r) * v n) (N : ℕ) :
    weighted r a u N =
    (1-r) * weighted r (inc a) v N + r^N * u N * pref a N := by
  unfold weighted
  induction N with
  | zero => simp [pref]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, pow_succ]
    have ep : pref a (n+1) = pref a n + a n := sum_range_succ a n
    unfold inc
    rw [ep]
    linear_combination r^n * (pref a n + a n) * shift n

theorem exact_transfer (r : ℝ) (w : ℕ → ℕ → ℝ)
    (shift : ∀ h n, w (h+1) n - r * w (h+1) (n+1) = (1-r) * w h n)
    (N k : ℕ) (a : ℕ → ℝ) :
    weighted r a (w k) N =
    (1-r)^k * weighted r (rows k a) (w 0) N + edge r w N k a := by
  induction k generalizing a with
  | zero => simp [rows, edge]
  | succ k ih =>
    rw [partial_summation r a _ _ (shift k), ih (inc a), edge, rows, pow_succ]
    ring

def grid (q : ℕ) (n : ℕ) : ℝ := if q ∣ n+1 then (q : ℝ) else 0

theorem finite_certificate (q : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (w : ℕ → ℕ → ℝ) (hw : w 0 = grid q)
    (shift : ∀ h n, w (h+1) n - r * w (h+1) (n+1) = (1-r) * w h n)
    (N k : ℕ) (a : ℕ → ℝ) (b : ℝ)
    (small : ∀ n, |a n| ≤ 1)
    (close : ∀ n, |1 - w k n| ≤ b)
    (signs : ∀ n < N, q ∣ n+1 → rows k a n ≤ 0) :
    (∑ n ∈ range N, r^n * a n) ≤
      b * (∑ n ∈ range N, r^n) + edge r w N k a := by
  have hs : weighted r (rows k a) (w 0) N ≤ 0 := by
    rw [hw]
    apply sum_nonpos
    intro n hn
    by_cases hd : q ∣ n+1
    · rw [grid, if_pos hd]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hr n) (Nat.cast_nonneg q))
        (signs n (mem_range.mp hn) hd)
    · simp [grid, hd]
  have hwk : weighted r a (w k) N ≤ edge r w N k a := by
    rw [exact_transfer r w shift]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.mpr hr'.le) k) hs)
  refine le_trans ?_ (add_le_add (le_refl _) hwk)
  unfold weighted
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have hd : (1 - w k n) * a n ≤ b := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    simpa using mul_le_mul (close n) (small n) (abs_nonneg (a n))
      (le_trans (abs_nonneg _) (close n))
  have := mul_le_mul_of_nonneg_left hd (pow_nonneg hr n)
  linarith

#print axioms exact_transfer
#print axioms finite_certificate
-- The periodic geometric weights. No periodicity is assumed in the final identity.
def shiftSum (q : ℕ) (r : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range q, r^j * f (n+j)

def kernel (q : ℕ) (r : ℝ) : ℕ → ℕ → ℝ
  | 0 => grid q
  | h+1 => fun n => (1-r) / (1-r^q) * shiftSum q r (kernel q r h) n

theorem difference (r : ℝ) (f : ℕ → ℝ) (n q : ℕ) :
    shiftSum q r f n - r * shiftSum q r f (n+1) =
      f n - r^q * f (n+q) := by
  unfold shiftSum
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ,
      show n + 1 + q = n + (q + 1) by omega]
    linear_combination ih

theorem periodic (q : ℕ) (r : ℝ) (h : ℕ) :
    ∀ n, kernel q r h (n+q) = kernel q r h n := by
  induction h with
  | zero =>
    intro n
    simp only [kernel, grid, show n + q + 1 = (n+1) + q by omega,
      dvd_add_left (dvd_refl q)]
  | succ h ih =>
    intro n
    simp only [kernel, shiftSum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show n+q+j = n+j+q by omega, ih]

theorem kernel_eq (q : ℕ) (r : ℝ) (ne : 1-r^q ≠ 0) (h n : ℕ) :
    kernel q r (h+1) n - r * kernel q r (h+1) (n+1) = (1-r) * kernel q r h n := by
  simp only [kernel]
  rw [← mul_assoc r, mul_comm r, mul_assoc, ← mul_sub, difference, periodic]
  rw [← one_sub_mul, ← mul_assoc, div_mul_cancel₀ _ ne]

theorem grid_transfer (q : ℕ) (r : ℝ) (ne : 1-r^q ≠ 0)
    (N k : ℕ) (a : ℕ → ℝ) :
    weighted r a (kernel q r k) N =
    (1-r)^k * weighted r (rows k a) (grid q) N + edge r (kernel q r) N k a := by
  exact exact_transfer r (kernel q r) (kernel_eq q r ne) N k a

#print axioms kernel_eq
#print axioms grid_transfer

def window (q : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range q, f (n+j)

theorem window_move (q : ℕ) (f : ℕ → ℝ) (hp : ∀ n, f (n+q) = f n) (n : ℕ) :
    window q f n = window q f (n+1) := by
  have h := difference 1 f n q
  rw [hp] at h
  simpa [shiftSum, window, sub_eq_zero] using h

theorem grid_window (q : ℕ) (hq : 0 < q) (n : ℕ) :
    window q (grid q) n = q := by
  induction n with
  | zero =>
    unfold window
    rw [sum_eq_single (q-1)]
    · simp [grid, Nat.sub_add_cancel hq]
    · intro j hj hj'
      have hl := mem_range.mp hj
      have hd : ¬ q ∣ j+1 := by
        intro h
        have := Nat.le_of_dvd (Nat.succ_pos j) h
        omega
      simp [grid, hd]
    · intro hn
      exact False.elim (hn (mem_range.mpr (by omega)))
  | succ n ih =>
    have hp : ∀ j, grid q (j+q) = grid q j := periodic q 0 0
    exact (window_move q (grid q) hp n).symm.trans ih

theorem kernel_window (q : ℕ) (hq : 0 < q) (r : ℝ)
    (hr : r < 1) (ne : 1-r^q ≠ 0) (h n : ℕ) :
    window q (kernel q r h) n = q := by
  induction h with
  | zero => exact grid_window q hq n
  | succ h ih =>
    have eq : (1-r) * window q (kernel q r (h+1)) n =
        (1-r) * window q (kernel q r h) n := by
      calc
        _ = window q (kernel q r (h+1)) n - r * window q (kernel q r (h+1)) (n+1) := by
          rw [← window_move q _ (periodic q r (h+1)) n]; ring
        _ = _ := by
          unfold window
          rw [mul_sum, ← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intro j _
          rw [show n+1+j = n+j+1 by omega, kernel_eq q r ne]
    exact (mul_left_cancel₀ (sub_ne_zero.mpr hr.ne') eq).trans ih

def den (q : ℕ) (r : ℝ) := ∑ j ∈ range q, r^j

theorem normalized (q : ℕ) (r : ℝ) (ne : 1-r^q ≠ 0) (h n : ℕ) :
    den q r * kernel q r (h+1) n = shiftSum q r (kernel q r h) n := by
  have eq : den q r * (1-r) = 1-r^q := by
    have h0 := difference r (fun _ => 1) 0 q
    simp only [shiftSum, mul_one] at h0
    unfold den
    linear_combination h0
  rw [kernel, ← mul_assoc, ← mul_div_assoc, eq, div_self ne, one_mul]

#print axioms normalized
#print axioms kernel_window
end DyadicCheck
