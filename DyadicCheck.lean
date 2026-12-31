import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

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

noncomputable def kernel (q : ℕ) (r : ℝ) : ℕ → ℕ → ℝ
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
      Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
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

theorem den_bounds (q : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (lo : 1/2 ≤ r^q) :
    (q : ℝ)/2 ≤ den q r ∧ den q r ≤ q := by
  constructor
  · calc
      _ = ∑ _j ∈ range q, (1/2:ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun j hj =>
        lo.trans (pow_le_pow_of_le_one hr hr'.le (mem_range.mp hj).le)
  · calc
      _ ≤ ∑ _j ∈ range q, (1:ℝ) := sum_le_sum fun j _ => pow_le_one₀ hr hr'.le
      _ = _ := by simp

theorem kernel_first (q : ℕ) (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (lo : 1/2 ≤ r^q) (ne : 1-r^q ≠ 0) (n : ℕ) :
    |1 - kernel q r 1 n| ≤ 1 := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hb := (den_bounds q r hr hr' lo).1
  have hd : 0 < den q r := by linarith
  have non : ∀ j, 0 ≤ kernel q r 0 j := by
    intro j
    simp only [kernel, grid]
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hn : 0 ≤ den q r * kernel q r 1 n := by
    rw [normalized q r ne 0]
    exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr _) (non _)
  have hu : den q r * kernel q r 1 n ≤ q := by
    rw [normalized q r ne 0]
    refine le_trans ?_ (kernel_window q hq r hr' ne 0 n).le
    exact sum_le_sum fun j _ => mul_le_of_le_one_left (non _) (pow_le_one₀ hr hr'.le)
  have hv : kernel q r 1 n ≤ 2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  have hl : 0 ≤ kernel q r 1 n := by
    apply le_of_mul_le_mul_left _ hd
    rwa [mul_zero]
  rw [abs_le]
  constructor <;> linarith

theorem kernel_decay (q : ℕ) (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (lo : 1/2 ≤ r^q) (ne : 1-r^q ≠ 0) (k : ℕ) :
    ∀ n, |1 - kernel q r (k+1) n| ≤ (1/2:ℝ)^k := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero]
    exact kernel_first q hq r hr hr' lo ne n
  | succ k ih =>
    intro n
    obtain ⟨hL,hU⟩ := den_bounds q r hr hr' lo
    have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
    have hd : 0 < den q r := by linarith
    have eq : den q r * (1 - kernel q r (k+1+1) n) =
        ∑ j ∈ range q, (r^j - 1/2) * (1 - kernel q r (k+1) (n+j)) := by
      rw [mul_sub, mul_one, normalized q r ne]
      have hw := kernel_window q hq r hr' ne (k+1) n
      unfold window at hw
      simp only [sub_mul, mul_sub, mul_one, sum_sub_distrib, ← mul_sum, hw, shiftSum, den]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    apply le_of_mul_le_mul_left _ hd
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, eq]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ j ∈ range q, (r^j - 1/2) * (1/2:ℝ)^k := by
        apply sum_le_sum
        intro j hj
        have hh : 0 ≤ r^j - 1/2 :=
          sub_nonneg.mpr (lo.trans (pow_le_pow_of_le_one hr hr'.le (mem_range.mp hj).le))
        rw [abs_mul, abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_left (ih _) hh
      _ = (den q r - (q:ℝ)/2) * (1/2:ℝ)^k := by
        rw [← sum_mul, sum_sub_distrib]
        simp only [sum_const, card_range, nsmul_eq_mul, den]
        ring
      _ ≤ den q r * (1/2:ℝ)^(k+1) := by
        have hle : den q r - (q:ℝ)/2 ≤ den q r / 2 := by linarith
        have he := mul_le_mul_of_nonneg_right hle (pow_nonneg (show 0 ≤ (1/2:ℝ) by linarith) k)
        rw [pow_succ]
        linarith
#print axioms kernel_decay

def cost (t : ℝ) (a : ℕ → ℝ) (N : ℕ) := ∑ n ∈ range N, t^n * |a n|

theorem cost_nn (t : ℝ) (ht : 0 ≤ t) (a : ℕ → ℝ) (N : ℕ) : 0 ≤ cost t a N :=
  sum_nonneg fun n _ => mul_nonneg (pow_nonneg ht n) (abs_nonneg _)

theorem cost_step (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (a : ℕ → ℝ) (N : ℕ) :
    (1-t) * cost t (inc a) N ≤ cost t a N := by
  have hh := partial_summation t (fun n => |a n|) (fun _ => 1) (fun _ => 1)
    (by intro n; ring) N
  simp only [weighted, mul_one] at hh
  unfold cost
  rw [hh]
  apply le_add_of_le_of_nonneg
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht'.le)
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (abs_sum_le_sum_abs a (range (n+1))) (pow_nonneg ht _)
  · exact mul_nonneg (pow_nonneg ht N) (sum_nonneg fun n _ => abs_nonneg _)

theorem cost_terminal (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (a : ℕ → ℝ) (N : ℕ) :
    t^N * |pref a N| ≤ cost t a N := by
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg ht N)) ?_
  rw [mul_sum]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht ht'.le (mem_range.mp hn).le) (abs_nonneg _)

theorem edge_bound (r t R : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hR : 0 ≤ R) (hprod : r = R*t)
    (hgap : 1-r = 2*(1-t)) (w : ℕ → ℕ → ℝ) (hw : ∀ h n, |w (h+1) n| ≤ 2)
    (N k : ℕ) (a : ℕ → ℝ) :
    |edge r w N k a| ≤ 2 * ((2:ℝ)^k - 1) * R^N * cost t a N := by
  induction k generalizing a with
  | zero => simp [edge]
  | succ k ih =>
    have hh : |(1-r) * edge r w N k (inc a)| ≤
        2 * (2 * ((2:ℝ)^k - 1) * R^N) * cost t a N := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr'.le)]
      refine le_trans (mul_le_mul_of_nonneg_left (ih (inc a)) (sub_nonneg.mpr hr'.le)) ?_
      rw [hgap]
      have h0 : 0 ≤ 2 * (2 * ((2:ℝ)^k - 1) * R^N) :=
        mul_nonneg (by linarith) (mul_nonneg
          (mul_nonneg (by linarith) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))) (pow_nonneg hR N))
      have h1 := mul_le_mul_of_nonneg_left (cost_step t ht ht' a N) h0
      linarith
    have he : |r^N * w (k+1) N * pref a N| ≤ 2 * R^N * cost t a N := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr N)]
      calc
        _ ≤ r^N * 2 * |pref a N| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw k N) (pow_nonneg hr N)) (abs_nonneg _)
        _ = 2 * R^N * (t^N * |pref a N|) := by rw [hprod, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cost_terminal t ht ht' a N)
          (mul_nonneg (by linarith) (pow_nonneg hR N))
    rw [edge]
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add hh he) ?_
    rw [pow_succ (2:ℝ)]
    exact le_of_eq (by ring)

theorem concrete_bound (q : ℕ) (hq : 0 < q) (r t R : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (lo : 1/2 ≤ r^q) (ne : 1-r^q ≠ 0)
    (ht : 0 ≤ t) (ht' : t < 1) (hR : 0 ≤ R) (hprod : r = R*t)
    (hgap : 1-r = 2*(1-t)) (N k : ℕ) (a : ℕ → ℝ)
    (small : ∀ n, |a n| ≤ 1)
    (signs : ∀ n < N, q ∣ n+1 → rows (k+1) a n ≤ 0) :
    (∑ n ∈ range N, r^n * a n) ≤
      (1/2:ℝ)^k * (∑ n ∈ range N, r^n) +
      2 * ((2:ℝ)^(k+1)-1) * R^N * cost t a N := by
  have hw : ∀ h n, |kernel q r (h+1) n| ≤ 2 := by
    intro h n
    have hh := kernel_decay q hq r hr hr' lo ne h n
    have hu : (1/2:ℝ)^h ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  have hc := finite_certificate q r hr hr' (kernel q r) rfl
    (kernel_eq q r ne) N (k+1) a _ small (kernel_decay q hq r hr hr' lo ne k) signs
  exact hc.trans (add_le_add (le_refl _) ((le_abs_self _).trans
    (edge_bound r t R hr hr' ht ht' hR hprod hgap _ hw N (k+1) a)))

#print axioms edge_bound
#print axioms concrete_bound

theorem geometric (N : ℕ) (z : ℝ) :
    (1-z)*den N z = 1-z^N := by
  have h := difference z (fun _ => 1) 0 N
  simp only [shiftSum, mul_one] at h
  unfold den
  linear_combination h

theorem geometric_bound (N : ℕ) (z M : ℝ) (hz : 0 ≤ z) (hz' : z < 1)
    (hm : 1 ≤ M * (1-z)) :
    den N z ≤ M := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hz')
  rw [geometric]
  linarith [pow_nonneg hz N]

theorem one_half_after (d : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz' : z < 1)
    (hm : 1 ≤ (d:ℝ) * (1-z)) : z^d ≤ 1/2 := by
  have lower : (d:ℝ) * z^d ≤ den d z := by
    calc
      _ = ∑ _j ∈ range d, z^d := by simp
      _ ≤ _ := sum_le_sum fun _ hj => pow_le_pow_of_le_one hz hz'.le (mem_range.mp hj).le
  have hh := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hz'.le)
  rw [geometric] at hh
  have hi := mul_le_mul_of_nonneg_right hm (pow_nonneg hz d)
  linarith

theorem cost_bound (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (a : ℕ → ℝ) (small : ∀ n, |a n| ≤ 1) :
    cost t a N ≤ den N t := by
  exact sum_le_sum fun n _ => mul_le_of_le_one_right (pow_nonneg ht n) (small n)

/-- At each scale only the sign conditions at the multiples of q are required.
    This theorem does not prove that infinite family of arithmetic signs. -/
theorem sparse_bound (q N k : ℕ) (qscale : q = 2^(k+1)) (cut : N = (8*q)*(3*(k+1)))
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 1 ≤ 4 * (q:ℝ) * (1-r)) (hU : (q:ℝ) * (1-r) ≤ 1/2)
    (a : ℕ → ℝ) (small : ∀ n, |a n| ≤ 1)
    (signs : ∀ n < N, q ∣ n+1 → rows (k+1) a n ≤ 0) :
    (∑ n ∈ range N, r^n * a n) ≤ 24 := by
  have hq : 0 < q := by rw [qscale]; exact Nat.pow_pos (by decide)
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have qr : (q:ℝ) = (2:ℝ)^(k+1) := by simp [qscale]
  have inv : (1/2:ℝ)^(k+1) * q = 1 := by
    rw [qr, ← mul_pow, show (1/2:ℝ) * 2 = 1 by ring, one_pow]
  have lo : 1/2 ≤ r^q := by
    have hb : den q r ≤ q := by
      calc
        _ ≤ ∑ _j ∈ range q, (1:ℝ) := sum_le_sum fun _ _ => pow_le_one₀ hr hr'.le
        _ = _ := by simp
    have ha := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr'.le)
    rw [geometric] at ha
    linarith
  have ne : 1-r^q ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hr hr' hq.ne').ne'
  let t := (1+r)/2
  let R := r/t
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hR : 0 ≤ R := div_nonneg hr ht.le
  have hprod : r = R*t := (div_mul_cancel₀ r ht.ne').symm
  have hR' : R < 1 := by
    apply (div_lt_one ht).mpr
    unfold t
    linarith
  have hgap : 1-r = 2*(1-t) := by unfold t; ring
  have rle : t-r ≤ 1-R := by
    have h := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hR'.le)
    linarith
  have hm : 1 ≤ ((8*q:ℕ):ℝ) * (1-R) := by
    have htq := mul_le_mul_of_nonneg_left rle hp.le
    push_cast
    unfold t at htq
    linarith
  have hstep := one_half_after (8*q) R hR hR' hm
  have hpow : R^N ≤ ((1/2:ℝ)^(k+1))^3 := by
    rw [cut, Nat.mul_comm 3, pow_mul R, ← pow_mul (1/2:ℝ)]
    exact pow_le_pow_left₀ (pow_nonneg hR _) hstep _
  have hA : (1/2:ℝ)^k * den N r ≤ 8 := by
    have hh := mul_le_mul_of_nonneg_left (geometric_bound N r (4*q) hr hr' hL)
      (pow_nonneg (show 0 ≤ (1/2:ℝ) by linarith) k)
    rw [pow_succ] at inv
    linarith
  have hB : cost t a N ≤ 8*q := by
    refine (cost_bound N t ht.le a small).trans (geometric_bound N t (8*q) ht.le ht' ?_)
    unfold t
    linarith
  have hC : 2 * ((2:ℝ)^(k+1)-1) * R^N * cost t a N ≤ 16 := by
    have h0 := pow_nonneg hR N
    have h1 : 0 ≤ 2 * ((2:ℝ)^(k+1)-1) := by
      have : (1:ℝ) ≤ (2:ℝ)^(k+1) := one_le_pow₀ (by linarith)
      linarith
    calc
      _ ≤ 2 * (q:ℝ) * ((1/2:ℝ)^(k+1))^3 * (8*q) :=
        mul_le_mul (mul_le_mul (by linarith) hpow h0 (by linarith)) hB
          (cost_nn t ht.le a N) (mul_nonneg (by linarith) (h0.trans hpow))
      _ = 16 * (1/2:ℝ)^(k+1) * ((1/2:ℝ)^(k+1) * q)^2 := by ring
      _ ≤ 16 := by
        rw [inv, one_pow, mul_one]
        have hfrac : (1/2:ℝ)^(k+1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
  have H := concrete_bound q hq r t R hr hr' lo ne ht.le ht' hR hprod hgap N k a small signs
  unfold den at hA
  linarith

#print axioms sparse_bound

theorem extend_cut (q N k : ℕ) (qscale : q = 2^(k+1)) (cut : N = (8*q)*(3*(k+1)))
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 1 ≤ 4 * (q:ℝ) * (1-r)) (hU : (q:ℝ) * (1-r) ≤ 1/2)
    (a : ℕ → ℝ) (small : ∀ n, |a n| ≤ 1)
    (signs : ∀ n < N, q ∣ n+1 → rows (k+1) a n ≤ 0) (m : ℕ) :
    (∑ n ∈ range (N+m), r^n * a n) ≤ 28 := by
  have hs := sparse_bound q N k qscale cut r hr hr' hL hU a small signs
  have qr : (q:ℝ) = (2:ℝ)^(k+1) := by simp [qscale]
  have inv : (1/2:ℝ)^(k+1) * q = 1 := by
    rw [qr, ← mul_pow, show (1/2:ℝ) * 2 = 1 by ring, one_pow]
  have hstep : r^(8*q) ≤ 1/2 := by
    apply one_half_after _ _ hr hr'
    push_cast
    linarith
  have hp : r^N ≤ (1/2:ℝ)^(k+1) := by
    rw [cut, pow_mul]
    exact (pow_le_pow_of_le_one (pow_nonneg hr _) (pow_le_one₀ hr hr'.le)
      (show k+1 ≤ 3*(k+1) by omega)).trans
      (pow_le_pow_left₀ (pow_nonneg hr _) hstep _)
  have ht : (∑ j ∈ range m, r^(N+j) * a (N+j)) ≤ 4 := by
    calc
      _ ≤ r^N * den m r := by
        unfold den
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rw [← pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hr _) ((le_abs_self _).trans (small _))
      _ ≤ (1/2:ℝ)^(k+1) * (4*q) := mul_le_mul hp (geometric_bound m r _ hr hr' hL)
        (sum_nonneg fun j _ => pow_nonneg hr _) ((pow_nonneg hr _).trans hp)
      _ = 4 := by linarith
  rw [sum_range_add]
  linarith
#print axioms extend_cut

def SparseSigns (a : ℕ → ℝ) : Prop :=
  ∀ h j : ℕ, 1 ≤ h → 1 ≤ j → j ≤ 24*h → rows h a (j*2^h - 1) ≤ 0

theorem choose_scale (r : ℝ) (hr : 3/4 ≤ r) (hr' : r < 1) :
    ∃ k : ℕ, 1 ≤ 4 * (2:ℝ)^(k+1) * (1-r) ∧ (2:ℝ)^(k+1) * (1-r) ≤ 1/2 := by
  classical
  have big : ∀ n : ℕ, (n:ℝ) ≤ (2:ℝ)^(n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : (1:ℝ) ≤ (2:ℝ)^(n+1) := one_le_pow₀ (by linarith)
      rw [Nat.cast_succ, pow_succ (2:ℝ) (n+1)]
      linarith
  have ex : ∃ k : ℕ, 1 ≤ 4 * (2:ℝ)^(k+1) * (1-r) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / (1-r))
    have hn' := (div_lt_iff₀ (sub_pos.mpr hr')).mp hn
    have h := mul_le_mul_of_nonneg_right (big n) (sub_nonneg.mpr hr'.le)
    exact ⟨n, by linarith⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases e : Nat.find ex with
  | zero => rw [pow_one]; linarith
  | succ k =>
    have h : k < Nat.find ex := by omega
    have hc : ¬ 1 ≤ 4 * (2:ℝ)^(k+1) * (1-r) := Nat.find_min ex h
    rw [pow_succ (2:ℝ) (k+1)]
    linarith

theorem abel_bound (a : ℕ → ℝ) (small : ∀ n, |a n| ≤ 1)
    (samples : SparseSigns a) (r : ℝ) (hr : 3/4 ≤ r) (hr' : r < 1) :
    (∑' n : ℕ, r^n * a n) ≤ 28 := by
  have hr0 : 0 ≤ r := by linarith
  have ha : Summable (fun n : ℕ => r^n * a n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one hr0 hr')
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
    exact mul_le_of_le_one_right (pow_nonneg hr0 n) (small n)
  obtain ⟨k,hL,hU⟩ := choose_scale r hr hr'
  let q : ℕ := 2^(k+1)
  let N := (8*q)*(3*(k+1))
  have qr : (q:ℝ) = (2:ℝ)^(k+1) := by simp [q]
  rw [← qr] at hL hU
  have hs : ∀ n < N, q ∣ n+1 → rows (k+1) a n ≤ 0 := by
    intro n hn hd
    obtain ⟨j,hj⟩ := hd
    have hj0 : 1 ≤ j := by
      by_contra! hj0
      have he : j = 0 := by omega
      rw [he, mul_zero] at hj
      omega
    have hq : 0 < q := Nat.pow_pos (by decide)
    have hj1 : j ≤ 24*(k+1) := by
      apply le_of_mul_le_mul_left _ hq
      rw [← hj]
      have he : q * (24*(k+1)) = N := by unfold N; ring
      omega
    have hh := samples (k+1) j (by omega) hj0 hj1
    have he : j * 2^(k+1) - 1 = n := by
      rw [mul_comm]
      change q * j - 1 = n
      omega
    rwa [he] at hh
  apply le_of_tendsto ha.hasSum.tendsto_sum_nat
  apply Filter.eventually_atTop.2
  refine ⟨N, ?_⟩
  intro m hm
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact extend_cut q N k rfl rfl r hr0 hr' hL hU a small hs u
#print axioms abel_bound

theorem shift_rows (h : ℕ) (a b : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    rows h (fun i => (a i - ε * b i) / 2) n = (rows h a n - ε * rows h b n) / 2 := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih =>
    have e : inc (fun i => (a i - ε * b i) / 2) =
        (fun i => (inc a i - ε * inc b i) / 2) := by
      funext i
      unfold inc pref
      simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum]
    rw [rows, e]
    exact ih (inc a) (inc b)

/-- The samples may have a small positive excess above zero. -/
theorem slack_transfer (q N k : ℕ) (qscale : q = 2^(k+1)) (cut : N = (8*q)*(3*(k+1)))
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 1 ≤ 4 * (q:ℝ) * (1-r)) (hU : (q:ℝ) * (1-r) ≤ 1/2)
    (a : ℕ → ℝ) (small : ∀ n, |a n| ≤ 1) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (signs : ∀ n < N, q ∣ n+1 → rows (k+1) a n ≤ ε * rows (k+1) (fun _ => 1) n) :
    (∑' n : ℕ, r^n * a n) ≤ 56 + ε * (4*q) := by
  let b := fun n => (a n - ε * 1) / 2
  have hb : ∀ n, |b n| ≤ 1 := by
    intro n
    have h := abs_le.mp (small n)
    unfold b
    rw [abs_le]
    constructor <;> linarith
  have hs : ∀ n < N, q ∣ n+1 → rows (k+1) b n ≤ 0 := by
    intro n hn hd
    unfold b
    rw [shift_rows (k+1) a (fun _ => 1) ε]
    linarith [signs n hn hd]
  have ha : Summable (fun n : ℕ => r^n * a n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one hr hr')
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr n)]
    exact mul_le_of_le_one_right (pow_nonneg hr n) (small n)
  apply le_of_tendsto ha.hasSum.tendsto_sum_nat
  apply Filter.eventually_atTop.2
  refine ⟨N, ?_⟩
  intro m hm
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hi := extend_cut q N k qscale cut r hr hr' hL hU b hb hs u
  have hd := mul_le_mul_of_nonneg_left (geometric_bound (N+u) r _ hr hr' hL) he
  have eq : (∑ n ∈ range (N+u), r^n * a n) =
      2 * (∑ n ∈ range (N+u), r^n * b n) + ε * den (N+u) r := by
    unfold den
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold b
    ring
  rw [eq]
  linarith

#print axioms slack_transfer

def baseRow (h : ℕ) : ℕ → ℝ := rows h (fun _ => 1)
theorem rows_step (a : ℕ → ℝ) (h : ℕ) :
    rows (h+1) a = inc (rows h a) := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih => exact ih (inc a)

theorem baseRec (h n : ℕ) :
    baseRow (h+1) (n+1) = baseRow (h+1) n + baseRow h (n+1) := by
  unfold baseRow
  rw [rows_step]
  exact sum_range_succ _ _

theorem baseZero (h : ℕ) : baseRow h 0 = 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold baseRow at *
    rw [rows_step]
    simpa [inc,pref] using ih

theorem baseRatio (h n : ℕ) :
    ((n:ℝ) + h + 1) * baseRow h n = ((h:ℝ)+1) * baseRow (h+1) n := by
  induction h generalizing n with
  | zero =>
    have hh : baseRow 1 n = (n:ℝ)+1 := by
      simp [baseRow, rows, inc, pref]
    have h0 : baseRow 0 n = 1 := rfl
    rw [h0, hh]
    simp
  | succ h ih =>
    induction n with
    | zero => simp [baseZero]
    | succ n hn =>
      have b := ih (n+1)
      rw [Nat.cast_succ] at b
      rw [baseRec (h+1) n, Nat.cast_succ n]
      have d := baseRec h n
      rw [Nat.cast_succ h] at hn ⊢
      linear_combination hn + b + ((n:ℝ)+h+2) * d

theorem bounded_lift (a : ℕ → ℝ) (d N : ℕ) (M : ℝ)
    (head : ∀ i ≤ N, |rows d a i| ≤ M) (L : ℕ) :
    ∀ i ≤ N, |rows (d+L) a i| ≤ M * baseRow L i := by
  induction L with
  | zero =>
    intro i hi
    change |rows d a i| ≤ M * 1
    rw [mul_one]
    exact head i hi
  | succ L ih =>
    intro i hi
    rw [← Nat.add_assoc, rows_step]
    unfold baseRow
    rw [rows_step]
    unfold inc pref
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro n hn
    have := mem_range.mp hn
    exact ih n (by omega)

#print axioms bounded_lift
#print axioms baseRatio

/-- A hostile continuation puts +1 at each unknown position. -/
def worst (a : ℕ → ℝ) (Y : ℕ) (i : ℕ) : ℝ := if i < Y then a i else 1

theorem rows_order (a b : ℕ → ℝ) (hab : ∀ i, a i ≤ b i) (h n : ℕ) :
    rows h a n ≤ rows h b n := by
  induction h generalizing n with
  | zero => exact hab _
  | succ h ih =>
    rw [rows_step, rows_step]
    unfold inc pref
    exact sum_le_sum fun i _ => ih i

theorem worst_valid (a : ℕ → ℝ) (Y h n : ℕ) (small : ∀ i, a i ≤ 1)
    (verified : rows h (worst a Y) n ≤ 0) :
    rows h a n ≤ 0 := by
  refine le_trans (rows_order a (worst a Y) ?_ h n) verified
  intro i
  unfold worst
  split
  · exact le_rfl
  · exact small i
#print axioms worst_valid

-- Arithmetic specialization. Index i corresponds to the positive integer i+1.
def liouvilleSeq (i : ℕ) : ℝ :=
  if (i+1).primeFactorsList.length % 2 = 0 then 1 else -1

theorem liouville_size (i : ℕ) : |liouvilleSeq i| ≤ 1 := by
  unfold liouvilleSeq
  split <;> simp

theorem liouville_abel (hs : SparseSigns liouvilleSeq)
    (r : ℝ) (hr : 3/4 ≤ r) (hr' : r < 1) :
    (∑' n : ℕ, r^n * liouvilleSeq n) ≤ 28 :=
  abel_bound liouvilleSeq liouville_size hs r hr hr'

def InputAt (h : ℕ) (ε : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
     rows h liouvilleSeq (j*2^h - 1) ≤ ε * baseRow h (j*2^h - 1)

theorem liouville_slack (r : ℝ) (hr : 3/4 ≤ r) (hr' : r < 1) :
    ∃ h : ℕ, 1 ≤ h ∧ 1 ≤ 4 * (2:ℝ)^h * (1-r) ∧ (2:ℝ)^h * (1-r) ≤ 1/2 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → InputAt h ε →
        (∑' n : ℕ, r^n * liouvilleSeq n) ≤ 56 + ε * (4 * (2:ℝ)^h) := by
  obtain ⟨k,hL,hU⟩ := choose_scale r hr hr'
  refine ⟨k+1, by omega, hL, hU, ?_⟩
  intro ε he he' hi
  let q : ℕ := 2^(k+1)
  let N := (8*q)*(3*(k+1))
  have qr : (q:ℝ) = (2:ℝ)^(k+1) := by simp [q]
  rw [← qr] at hL hU ⊢
  apply slack_transfer q N k rfl rfl r (by linarith) hr' hL hU _ liouville_size ε he he'
  intro n hn hd
  obtain ⟨j,hj⟩ := hd
  have hj0 : 1 ≤ j := by
    by_contra! hj0
    have heq : j = 0 := by omega
    rw [heq, mul_zero] at hj
    omega
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hj1 : j ≤ 24*(k+1) := by
    apply le_of_mul_le_mul_left _ hq
    rw [← hj]
    have heq : q * (24*(k+1)) = N := by unfold N; ring
    omega
  have hh := hi j hj0 hj1
  have heq : j * 2^(k+1) - 1 = n := by
    rw [mul_comm]
    change q * j - 1 = n
    omega
  rw [heq] at hh
  exact hh

#print axioms liouville_abel
#print axioms liouville_slack
end DyadicCheck

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

def coeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n.primeFactorsList.length % 2 = 0 then 1 else -1

def D : ℕ → ℕ → ℤ
  | 0, n => coeff n
  | h+1, n => ∑ i ∈ range n, D h (i+1)

def B (h N : ℕ) : ℤ := ((N+h-1).choose h : ℤ)

def WAt (m h : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
    ((2:ℤ)^h)^(m-1) * (max (D h (j*2^h)) 0)^(2*m) ≤
      (B h (j*2^h))^(2*m)

def W : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, WAt m h

def alpha (m : ℕ) : ℝ := ((m:ℝ)-1) / (2*m)
def nu (m : ℕ) : ℝ := 1 - alpha m

theorem D_cast (h i : ℕ) : (D h (i+1) : ℝ) = rows h liouvilleSeq i := by
  induction h generalizing i with
  | zero =>
    simp only [D, coeff, Nat.succ_ne_zero, ↓reduceIte, rows, liouvilleSeq]
    split <;> simp
  | succ h ih =>
    rw [D, rows_step]
    simp only [Int.cast_sum, ih, inc, pref]

theorem base_choose (h i : ℕ) : baseRow h i = ((i+h).choose h : ℝ) := by
  induction h generalizing i with
  | zero => simp [baseRow, rows]
  | succ h ih =>
    induction i with
    | zero => simp [baseZero]
    | succ i hi =>
      rw [baseRec, hi, ih, show i + 1 + (h + 1) = (i + 1 + h) + 1 by omega,
        Nat.choose_succ_succ', Nat.cast_add, show i + 1 + h = i + (h+1) by omega]
      exact add_comm _ _

theorem B_cast (h i : ℕ) : (B h (i+1) : ℝ) = baseRow h i := by
  rw [base_choose, B, show i+1+h-1=i+h by omega, Int.cast_natCast]

theorem alpha_range {m : ℕ} (hm : 2 ≤ m) : 0 < alpha m ∧ alpha m < 1/2 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (2:ℝ)*m := by linarith
  unfold alpha
  exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem nu_range {m : ℕ} (hm : 2 ≤ m) : 1/2 < nu m ∧ nu m < 1 := by
  obtain ⟨a,b⟩ := alpha_range hm
  unfold nu
  constructor <;> linarith

theorem exponent_bridge {m : ℕ} (hm : 2 ≤ m) {q d b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    q^(m-1) * (max d 0)^(2*m) ≤ b^(2*m) ↔ d ≤ q ^ (-alpha m) * b := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have he : alpha m * ((2*m:ℕ) : ℝ) = ((m-1:ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    unfold alpha
    exact div_mul_cancel₀ _ (by linarith)
  have hq' := Real.rpow_pos_of_pos hq (alpha m)
  have hp : q^(m-1) = (q ^ alpha m)^(2*m) := by
    rw [← Real.rpow_mul_natCast hq.le, he, Real.rpow_natCast]
  rw [hp, ← mul_pow, pow_le_pow_iff_left₀
    (mul_nonneg hq'.le (le_max_right _ _)) hb (by omega : 2*m ≠ 0),
    Real.rpow_neg hq.le, ← le_inv_mul_iff₀ hq', max_le_iff]
  exact and_iff_left (mul_nonneg (inv_nonneg.mpr hq'.le) hb)

theorem WAt_iff {m h : ℕ} (hm : 2 ≤ m) :
    WAt m h ↔ InputAt h (((2:ℝ)^h) ^ (-alpha m)) := by
  unfold WAt InputAt
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  have hjp : 0 < j := by omega
  have hN : 0 < j * 2^h := by positivity
  obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [e, Nat.succ_sub_one]
  have hb : 0 ≤ (B h (i+1) : ℝ) := by unfold B; positivity
  rw [← D_cast, ← B_cast, ← exponent_bridge hm (by positivity) hb]
  norm_cast

def G (r : ℝ) := ∑' n : ℕ, r^n * liouvilleSeq n
def F (x : ℝ) := Real.exp (-x) * G (Real.exp (-x))

theorem geometric_liouville {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n : ℕ => r^n * liouvilleSeq n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_of_le_one_right (pow_nonneg h0 _) (liouville_size _)

theorem G_envelope {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : |G r| ≤ (1-r)⁻¹ := by
  have ha := geometric_liouville h0 h1
  rw [G, ← Real.norm_eq_abs, ← tsum_geometric_of_lt_one h0 h1]
  exact (norm_tsum_le_tsum_norm ha.norm).trans <| ha.norm.tsum_le_tsum
    (fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
      exact mul_le_of_le_one_right (pow_nonneg h0 _) (liouville_size _))
    (summable_geometric_of_lt_one h0 h1)

theorem F_envelope {x : ℝ} (hx : 0 < x) : |F x| ≤ 1 / x := by
  have hr := Real.exp_pos (-x)
  have hr' := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  rw [F, abs_mul, abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (G_envelope hr.le hr') hr.le).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr hr') hx]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hr.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  linarith

theorem W_scale {m H : ℕ} (hm : 2 ≤ m) (hw : ∀ h ≥ H, WAt m h)
    {r : ℝ} (hr : 3/4 ≤ r) (hr' : r < 1) :
    ∃ h : ℕ, (2:ℝ)^h * (1-r) ≤ 1/2 ∧
      G r ≤ 56 + 4 * (2:ℝ)^H + 4 * ((2:ℝ)^h) ^ nu m := by
  obtain ⟨h,_,_,hu,hs⟩ := liouville_slack r hr hr'
  refine ⟨h,hu,?_⟩
  have hh : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hq : 0 < (2:ℝ)^h := by positivity
  by_cases hi : H ≤ h
  · have input := (WAt_iff hm).mp (hw h hi)
    have he := Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr (alpha_range hm).1.le)
    have hbound := hs _ (Real.rpow_pos_of_pos hq _).le he input
    have e : (((2:ℝ)^h) ^ nu m) = (2:ℝ)^h * ((2:ℝ)^h) ^ (-alpha m) := by
      rw [nu, sub_eq_add_neg, Real.rpow_add hq, Real.rpow_one]
    unfold G
    rw [e]
    linarith [show 0 ≤ (2:ℝ)^H by positivity]
  · have input : InputAt h 1 := by
      intro j _ _
      rw [one_mul]
      exact rows_order _ (fun _ => 1) (fun i => (le_abs_self _).trans (liouville_size i)) h _
    have hbound := hs 1 zero_le_one le_rfl input
    have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge hi : h ≤ H)
    unfold G
    linarith [Real.rpow_pos_of_pos hq (nu m)]

theorem W_fixed_F {m H : ℕ} (hm : 2 ≤ m) (hw : ∀ h ≥ H, WAt m h) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → F x ≤ C * x ^ (-nu m) := by
  let C : ℝ := 60 + 4 * 2^H
  have hC : 60 ≤ C := by unfold C; linarith [show 0 ≤ (2:ℝ)^H by positivity]
  have hν := nu_range hm
  have hν0 : 0 < nu m := by linarith
  refine ⟨C,by linarith,?_⟩
  intro x hx
  by_cases h : x ≤ 1/4
  · have hr := Real.exp_pos (-x)
    have hr' := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
    have hl : 3/4 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    obtain ⟨k,hu,hg⟩ := W_scale hm hw hl hr'
    have gap : x / 2 ≤ 1 - Real.exp (-x) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hr.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
      nlinarith [mul_le_mul_of_nonneg_right hl hx.le]
    have hk : (2:ℝ)^k ≤ x⁻¹ := by
      rw [← one_div, le_div_iff₀ hx]
      linarith [mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (2:ℝ)^k)]
    have hp := Real.rpow_le_rpow (by positivity) hk hν0.le
    rw [← Real.rpow_neg_eq_inv_rpow] at hp
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx (by linarith) (neg_nonpos.mpr hν0.le)
    rw [F]
    refine (mul_le_mul_of_nonneg_left hg hr.le).trans ?_
    refine (mul_le_of_le_one_left (by positivity) hr'.le).trans ?_
    have ht := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 56 + 4 * (2:ℝ)^H by positivity)
    unfold C
    linarith
  · refine ((le_abs_self _).trans (F_envelope hx)).trans ?_
    have hl : x⁻¹ ≤ 4 := by rw [← one_div, div_le_iff₀ hx]; linarith
    by_cases hx1 : x ≤ 1
    · have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (neg_nonpos.mpr hν0.le)
      rw [one_div]
      nlinarith
    · have hr := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1 : 1 ≤ x)
          (show (-1:ℝ) ≤ -nu m by linarith)
      rw [Real.rpow_neg_one] at hr
      rw [one_div]
      exact hr.trans (le_mul_of_one_le_left (by positivity) (by linarith))

#print axioms WAt_iff
#print axioms W_fixed_F
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction Set
open scoped ArithmeticFunction.zeta

def squareCoeff : ArithmeticFunction ℤ := liouville * ζ

theorem squareCoeff_mult : squareCoeff.IsMultiplicative :=
  isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

theorem squareCoeff_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    squareCoeff (p^(2*k)) = 1 ∧ squareCoeff (p^(2*k+1)) = 0 := by
  have e (m : ℕ) :
      squareCoeff (p^m) = ∑ i ∈ range (m+1), (-1:ℤ)^i := by
    rw [squareCoeff, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    exact sum_congr rfl fun i _ => by
      rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  simp only [e]
  induction k with
  | zero => norm_num [sum_range_succ]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    have a : (-1:ℤ)^(2*k+1+1) = 1 := by
      rw [show 2*k+1+1 = 2*(k+1) by omega, pow_mul]
      norm_num
    have b : (-1:ℤ)^(2*k+1+1+1) = -1 := by rw [pow_succ, a, one_mul]
    constructor
    · rw [sum_range_succ, ih.2, a, zero_add]
    · rw [sum_range_succ, b, sum_range_succ, ih.2, a]
      norm_num

theorem squareCoeff_support (n : ℕ) : squareCoeff n ≠ 0 → ∃ k : ℕ, k*k = n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => ⟨0, rfl⟩
  | prime_pow p k hp =>
    intro hn
    by_cases he : k % 2 = 0
    · exact ⟨p^(k/2), by rw [← pow_add, show k/2+k/2=k by omega]⟩
    · exact False.elim <| hn (by
        rw [show k=2*(k/2)+1 by omega]
        exact (squareCoeff_pp hp _).2)
  | coprime a b _ _ h ha hb =>
    rw [squareCoeff_mult.map_mul_of_coprime h]
    intro hn
    obtain ⟨i,hi⟩ := ha (left_ne_zero_of_mul hn)
    obtain ⟨j,hj⟩ := hb (right_ne_zero_of_mul hn)
    exact ⟨i*j, by rw [← hi, ← hj]; ring⟩

theorem squareCoeff_on_squares (n : ℕ) (hn : n ≠ 0) : squareCoeff (n*n) = 1 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    rw [← pow_add, ← two_mul]
    exact (squareCoeff_pp hp _).1
  | coprime a b ha hb h ia ib =>
    rw [show a*b*(a*b)=a^2*b^2 by ring,
        squareCoeff_mult.map_mul_of_coprime ((h.pow_left 2).pow_right 2), sq, sq,
        ia (by omega), ib (by omega), one_mul]

theorem liouville_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, liouville d = squareCoeff n :=
  coe_mul_zeta_apply.symm

theorem squares_tsum {K : Type*} [RCLike K] (f : ℕ → K) (h0 : f 0 = 0) :
    (∑' n, f n * (squareCoeff n : K)) = ∑' k, f (k*k) := by
  have hin : Function.Injective (fun k : ℕ => k*k) := by
    intro i j hij
    change i*i = j*j at hij
    nlinarith
  have hs : Function.support (fun n : ℕ => f n * (squareCoeff n : K)) ⊆
      Set.range (fun k : ℕ => k*k) := by
    intro n hn
    apply squareCoeff_support
    intro he
    exact hn (by simp [he])
  rw [← hin.tsum_eq hs]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl|hn
  · simp [h0]
  · simp [squareCoeff_on_squares n hn]

theorem square_transfer {K : Type*} [RCLike K] (f : ℕ → K) (h0 : f 0 = 0)
    (hs : Summable fun p : ℕ × ℕ => f (p.1*p.2) * (liouville p.2 : K)) :
    (∑' a : ℕ, ∑' b : ℕ, f (a*b) * (liouville b : K)) = ∑' k, f (k*k) := by
  let g : ℕ × ℕ → ℕ := fun p => p.1*p.2
  rw [← hs.tsum_prod, ← (hs.hasSum.tsum_fiberwise g).tsum_eq, ← squares_tsum f h0]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst n
    have hz : ∀ p : g ⁻¹' {0}, f (p.val.1*p.val.2) * (liouville p.val.2 : K) = 0 := by
      intro p
      have he : p.val.1*p.val.2 = 0 := p.property
      rw [he, h0, zero_mul]
    simp only [hz, tsum_zero, h0, zero_mul]
  · have ha : g ⁻¹' {n} = (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      ext p
      simp [g, Nat.mem_divisorsAntidiagonal, hn]
    rw [ha, Finset.tsum_subtype' n.divisorsAntidiagonal
      (fun p => f (p.1*p.2) * (liouville p.2 : K))]
    calc
      _ = ∑ p ∈ n.divisorsAntidiagonal, f n * (liouville p.2 : K) :=
        sum_congr rfl fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
      _ = f n * (squareCoeff n : K) := by
        rw [← mul_sum, ← Nat.map_div_left_divisors, sum_map, ← liouville_divisors, Int.cast_sum]
        rfl

#print axioms squareCoeff_pp
#print axioms square_transfer
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set
open scoped Topology

theorem RH_of_right (hr : ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hz htriv hone
  have hs : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hΓ : Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, rfl⟩ := Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => simp at hs
    | succ n =>
      apply htriv
      exact ⟨n, by push_cast; ring⟩
  refine le_antisymm (le_of_not_gt fun hh => hr s hh hz) ?_
  by_contra! hh
  have hr' : 1/2 < (1-s).re := by rw [sub_re, one_re]; linarith
  apply hr (1-s) hr'
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hone.symm), completedRiemannZeta_one_sub]
  rw [riemannZeta_def_of_ne_zero hs] at hz
  rw [(div_eq_zero_iff.mp hz).resolve_right hΓ, zero_div]

def regularZeta (s : ℂ) :=
  ((s-1)*completedRiemannZeta₀ s + 1/s) * (Gammaℝ s)⁻¹

theorem regularZeta_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularZeta s = (s-1)*riemannZeta s := by
  rw [regularZeta, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq,
    div_eq_mul_inv _ (Gammaℝ s), ← mul_assoc]
  congr 1
  have hn : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  <;> ring

theorem regularZeta_diff {s : ℂ} (h0 : s ≠ 0) : DifferentiableAt ℂ regularZeta s := by
  unfold regularZeta
  exact (((differentiableAt_id.sub_const 1).mul (differentiable_completedZeta₀ s)).add
    (differentiableAt_const 1 |>.div differentiableAt_id h0)).mul (differentiable_Gammaℝ_inv s)

def band (b : ℝ) := {s : ℂ | b < s.re} ∩ {s : ℂ | s.re < 2}

theorem band_product {b : ℝ} (hb : 1/2 ≤ b) (hb1 : b < 1)
    (J : ℂ → ℂ) (hd : DifferentiableOn ℂ J (band b))
    (he : ∀ s : ℂ, 1 < s.re → (s-1)*riemannZeta s * J s = Gamma s * riemannZeta (2*s))
    {s : ℂ} (hs : s ∈ band b) :
    regularZeta s * J s = Gamma s * riemannZeta (2*s) := by
  have ho : IsOpen (band b) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hc : IsPreconnected (band b) :=
    ((convex_halfSpace_re_gt b).inter (convex_halfSpace_re_lt 2)).isPreconnected
  have hm : (3/2:ℂ) ∈ band b := by
    change b < (3/2:ℂ).re ∧ (3/2:ℂ).re < 2
    norm_num
    <;> linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := fun w => regularZeta w * J w) (g := fun w => Gamma w * riemannZeta (2*w))
    ?_ ?_ hc hm ?_ hs
  · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    have hz' : b < z.re := hz.1
    have h0 : z ≠ 0 := by rintro rfl; simp only [zero_re] at hz'; linarith
    exact (regularZeta_diff h0).differentiableWithinAt.mul (hd z hz)
  · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    have hz' : b < z.re := hz.1
    have hΓ : ∀ n : ℕ, z ≠ -n := by
      intro n heq
      rw [heq, neg_re, natCast_re] at hz'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 2*z ≠ 1 := by
      intro eq
      have h := congrArg Complex.re eq
      rw [two_mul, add_re, one_re] at h
      linarith
    exact ((differentiableAt_Gamma z hΓ).mul ((differentiableAt_riemannZeta h1).comp z
      (differentiableAt_id.const_mul 2))).differentiableWithinAt
  · have ha : ∀ᶠ z : ℂ in 𝓝 (3/2:ℂ), 1 < z.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [ha] with z hz
    have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
    rw [regularZeta_eq h0 h1]
    exact he z hz

theorem right_of_product {b : ℝ} (hb : 1/2 ≤ b) (hb1 : b < 1)
    (J : ℂ → ℂ) (hd : DifferentiableOn ℂ J (band b))
    (he : ∀ s : ℂ, 1 < s.re → (s-1)*riemannZeta s * J s = Gamma s * riemannZeta (2*s))
    (s : ℂ) (hs : b < s.re) : riemannZeta s ≠ 0 := by
  by_cases h : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h
  have h0 : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at h0
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at h
  have hj := band_product hb hb1 J hd he (s := s) ⟨hs,by change s.re < 2; linarith⟩
  have hz : riemannZeta (2*s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [two_mul, add_re]; linarith)
  intro hzero
  rw [regularZeta_eq hs0 hs1, hzero, mul_zero, zero_mul] at hj
  exact mul_ne_zero (Gamma_ne_zero_of_re_pos h0) hz hj.symm

#print axioms RH_of_right
#print axioms band_product
#print axioms right_of_product
end RoundTwo
end
