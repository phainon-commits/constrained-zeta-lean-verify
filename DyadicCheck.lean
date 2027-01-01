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
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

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
  ring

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
    linarith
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

noncomputable section
namespace RoundTwo
open DyadicCheck ArithmeticFunction Set Real

theorem liouville_succ (n : ℕ) : (liouville (n+1) : ℝ) = liouvilleSeq n := by
  rw [liouville_apply (Nat.succ_ne_zero n), cardFactors_apply, liouvilleSeq]
  split
  next h => rw [(Nat.even_iff.mpr h).neg_one_pow]; simp
  next h =>
    have ho : Odd (n+1).primeFactorsList.length := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)
    rw [ho.neg_one_pow]
    simp

theorem liouville_abs (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => rw [liouville_succ]; exact liouville_size n

def heat (n : ℕ) (t : ℝ) : ℝ := exp (-(n:ℝ)*t)
def vterm (n : ℕ) (t : ℝ) := ((liouville n : ℝ) / n) * heat n t
def V (t : ℝ) : ℝ := ∑' n, vterm n t

theorem heat_pow (n : ℕ) (t : ℝ) : heat n t = exp (-t)^n := by
  rw [heat, neg_mul, ← mul_neg, Real.exp_nat_mul]

theorem heat_sum {t : ℝ} (ht : 0 < t) : Summable (fun n => heat n t) := by
  simp only [heat_pow]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))

theorem term_le_heat (n : ℕ) (t : ℝ) : ‖vterm n t‖ ≤ heat n t := by
  have hp : 0 ≤ heat n t := (Real.exp_pos _).le
  rw [vterm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
  apply mul_le_of_le_one_left hp
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      ((liouville_abs n).trans (by exact_mod_cast Nat.pos_of_ne_zero hn))

theorem V_sum {t : ℝ} (ht : 0 < t) : Summable (fun n => vterm n t) :=
  Summable.of_norm_bounded (heat_sum ht) (fun n => term_le_heat n t)

theorem V_envelope {t : ℝ} (ht : 0 < t) : |V t| ≤ 1/t := by
  have hv := V_sum ht
  have he := heat_sum ht
  have hp := Real.exp_pos (-t)
  have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs : (∑' n, heat n t) = (1-exp (-t))⁻¹ := by
    simp only [heat_pow]
    exact tsum_geometric_of_lt_one hp.le hl
  have hm := norm_tsum_le_tsum_norm hv.norm
  rw [hv.norm.tsum_eq_zero_add] at hm
  rw [he.tsum_eq_zero_add] at hs
  have h0 : heat 0 t = 1 := by simp [heat]
  have hv0 : vterm 0 t = 0 := by simp [vterm]
  have hs1 : (∑' n : ℕ, heat (n+1) t) ≤ 1/t := by
    rw [h0] at hs
    have hh : exp (-t) / (1-exp (-t)) ≤ 1/t := by
      rw [div_le_div_iff₀ (sub_pos.mpr hl) ht]
      have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hp.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ha
      linarith
    have h1 : (1-exp (-t))⁻¹ - 1 = exp (-t)/(1-exp (-t)) := by
      have : 1-exp (-t) ≠ 0 := sub_ne_zero.mpr hl.ne'
      field_simp
      ring
    linarith
  have htail := (summable_nat_add_iff 1).mpr hv.norm
  have hh := htail.tsum_le_tsum (fun n => term_le_heat (n+1) t) ((summable_nat_add_iff 1).mpr he)
  rw [hv0, norm_zero, zero_add, Real.norm_eq_abs] at hm
  exact hm.trans (hh.trans hs1)

theorem F_series {t : ℝ} (ht : 0 < t) :
    F t = ∑' n, (liouville n : ℝ) * heat n t := by
  have hs : Summable (fun n => (liouville n : ℝ) * heat n t) := by
    apply Summable.of_norm_bounded (heat_sum ht)
    intro n
    have hp : 0 ≤ heat n t := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_of_le_one_left hp (liouville_abs n)
  rw [hs.tsum_eq_zero_add]
  simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_add, F, G, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [liouville_succ, heat_pow, pow_succ]
  ring

theorem hasDerivAt_V {t : ℝ} (ht : 0 < t) : HasDerivAt V (-F t) t := by
  let g' (n : ℕ) (y : ℝ) := -((liouville n : ℝ) * heat n y)
  have hd (n : ℕ) (y : ℝ) : HasDerivAt (vterm n) (g' n y) y := by
    rcases eq_or_ne n 0 with rfl|hn
    · have he0 : vterm 0 = fun _ => 0 := by funext; simp [vterm]
      rw [he0]
      simpa [g'] using hasDerivAt_const y (0:ℝ)
    have h := (((hasDerivAt_id' y).const_mul (-(n:ℝ))).exp).const_mul ((liouville n : ℝ)/n)
    convert! h using 1
    unfold g' heat
    have hN : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Ioi (t/2)) : ‖g' n y‖ ≤ heat n (t/2) := by
    have hp : 0 ≤ heat n y := (Real.exp_pos _).le
    unfold g'
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    refine (mul_le_of_le_one_left hp (liouville_abs n)).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hy)
      (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have ht2 : t ∈ Ioi (t/2) := by exact half_lt_self ht
  rw [F_series ht, ← tsum_neg]
  exact hasDerivAt_tsum_of_isPreconnected (g := vterm) (g' := g') (heat_sum (half_pos ht))
    isOpen_Ioi isPreconnected_Ioi (fun n y _ => hd n y) hbound ht2 (V_sum ht) ht2

theorem majorant_mono {a C : ℝ} (ha : 0 < a)
    (hu : ∀ x : ℝ, 0 < x → F x ≤ C * x ^ (a-1)) :
    MonotoneOn (fun x : ℝ => V x + C/a * x^a) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun u : ℝ => V u + C/a * u^a) (-F x + C * x ^ (a-1)) x := by
    have h := (hasDerivAt_V hx).add
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).const_mul (C/a))
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at h
    exact h
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -F x + C * x ^ (a-1))
    (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  linarith [hu x (interior_subset hx)]

#print axioms hasDerivAt_V
#print axioms majorant_mono
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter ArithmeticFunction Asymptotics Set MeasureTheory
open scoped Topology

def Lsum (s : ℂ) := ∑' n : ℕ, 1 / (n:ℂ)^s * (liouville n : ℂ)

set_option maxHeartbeats 600000 in
theorem Lsum_mul {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * Lsum s = riemannZeta (2*s) := by
  let f (n : ℕ) := 1 / (n:ℂ)^s
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have h0 : f 0 = 0 := by
    simp [f, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
  have hmul (a b : ℕ) : f (a*b) = f a * f b := by
    simp only [f, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, one_div, mul_inv]
  have hg : Summable (fun n : ℕ => f n * (liouville n : ℂ)) := by
    apply Summable.of_norm_bounded hf.norm
    intro n
    rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (liouville_abs _)
  have hsum : Summable (fun p : ℕ × ℕ => f (p.1*p.2) * (liouville p.2 : ℂ)) := by
    have hh := summable_mul_of_summable_norm (f := f) (g := fun b : ℕ => f b * (liouville b : ℂ))
      hf.norm hg.norm
    exact hh.congr (fun p => by rw [hmul, mul_assoc])
  have hs2 : 1 < (2*s).re := by rw [two_mul, add_re]; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs, Lsum, zeta_eq_tsum_one_div_nat_cpow hs2]
  calc
    _ = ∑' a : ℕ, ∑' b : ℕ, f (a*b) * (liouville b : ℂ) := by
      change (∑' n, f n) * (∑' n, f n * (liouville n : ℂ)) = _
      simp only [hmul, mul_assoc, tsum_mul_left, tsum_mul_right]
    _ = ∑' k : ℕ, f (k*k) := square_transfer f h0 hsum
    _ = _ := by
      refine tsum_congr fun k => ?_
      unfold f
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, two_mul]
      rcases eq_or_ne k 0 with rfl|hk
      · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs),
              Complex.zero_cpow (Complex.ne_zero_of_one_lt_re (show 1 < (s+s).re by
                rw [add_re]; linarith))]
      · rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hk)]

def J (s : ℂ) := mellin (fun x : ℝ => (V x : ℂ)) (s - 1)

theorem J_eq {s : ℂ} (hs : 1 < s.re) : J s = Gamma (s-1) * Lsum s := by
  have hpos : 0 < (s-1).re := by rw [sub_re, one_re]; linarith
  let a (i : ℕ) : ℂ := (liouville i : ℂ)/i
  have ha (i : ℕ) : a i = 0 ∨ 0 < (i : ℝ) := by
    rcases eq_or_ne i 0 with rfl|hi
    · left; simp [a]
    · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))
  have hf (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasSum (fun i => a i * (Real.exp (-(i:ℝ)*t) : ℂ)) (V t : ℂ) := by
    simpa only [vterm, heat, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
      Complex.ofReal_natCast, a, V] using Complex.hasSum_ofReal.mpr (V_sum ht).hasSum
  have habs : Summable (fun i : ℕ => ‖a i‖ / (i:ℝ) ^ (s-1).re) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
      (Real.summable_one_div_nat_rpow.mpr hs)
    intro i
    rcases eq_or_ne i 0 with rfl|hi
    · simp [a, Real.zero_rpow (show s.re ≠ 0 by linarith)]
    have hi' : (i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    have he : (i:ℝ)^s.re = (i:ℝ) * (i:ℝ)^(s-1).re := by
      rw [mul_comm, ← Real.rpow_add_one hi', sub_re, one_re, sub_add_cancel]
    unfold a
    rw [norm_div, Complex.norm_natCast, div_div]
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, he]
    exact div_le_div_of_nonneg_right (liouville_abs i) (by positivity)
  have hm := hasSum_mellin (p := fun i : ℕ => (i:ℝ)) (a := a) ha hpos hf habs
  rw [J, ← hm.tsum_eq, Lsum, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Complex.ofReal_natCast]
  rcases eq_or_ne i 0 with rfl|hi
  · simp [a]
  have hi' : (i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have he : (i:ℂ)^s = (i:ℂ)*(i:ℂ)^(s-1) := by
    have hb := Complex.cpow_add (s-1) 1 hi'
    rw [sub_add_cancel, Complex.cpow_one, mul_comm] at hb
    exact hb
  unfold a
  rw [he]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem J_product (s : ℂ) (hs : 1 < s.re) :
    (s-1)*riemannZeta s * J s = Gamma s * riemannZeta (2*s) := by
  have h1 : s-1 ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    norm_num at hs
  have he := Complex.Gamma_add_one (s-1) h1
  rw [sub_add_cancel] at he
  rw [J_eq hs, ← Lsum_mul hs, he]
  ring

def VEstimate (a : ℝ) : Prop := ∃ C : ℝ, ∀ t : ℝ, 0 < t → |V t| ≤ C * t ^ a

theorem J_diff {a : ℝ} (hV : VEstimate a) :
    DifferentiableOn ℂ J (band (1-a)) := by
  obtain ⟨C,hC⟩ := hV
  let f : ℝ → ℂ := fun t => (V t : ℂ)
  have hfc : LocallyIntegrableOn f (Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    intro x hx
    exact (Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_V hx).continuousAt).continuousWithinAt
  have top : f =O[atTop] (fun t : ℝ => t ^ (-(1:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [f, Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg_one, one_mul,
      abs_of_pos (inv_pos.mpr ht)]
    simpa only [one_div] using V_envelope ht
  have bot : f =O[𝓝[>] (0:ℝ)] (fun t : ℝ => t ^ (-(-a))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [neg_neg, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht a)]
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hC t ht
  intro s hs
  have h1 : 1-a < s.re := hs.1
  have h2 : s.re < 2 := hs.2
  have ha : (s-1).re < 1 := by rw [sub_re, one_re]; linarith
  have hb : -a < (s-1).re := by rw [sub_re, one_re]; linarith
  exact ((mellin_differentiableAt_of_isBigO_rpow hfc top ha bot hb).comp s
    (differentiableAt_id.sub_const 1)).differentiableWithinAt

theorem right_of_V {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hv : VEstimate a)
    (s : ℂ) (hs : 1-a < s.re) : riemannZeta s ≠ 0 :=
  right_of_product (by linarith) (by linarith) J (J_diff hv) J_product s hs

theorem RH_of_V (hv : ∀ m : ℕ, 2 ≤ m → VEstimate (alpha m)) : RiemannHypothesis := by
  refine RH_of_right fun s hs => ?_
  have hp : 0 < 2*s.re-1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/(2*s.re-1)))
  have hm1 : (1:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm2 : 2 ≤ m := by
    have : 1 < m := by exact_mod_cast hm1
    omega
  have hh := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hm)
  obtain ⟨ha,ha'⟩ := alpha_range hm2
  apply right_of_V ha ha'.le (hv m hm2)
  rw [sub_lt_comm, alpha]
  apply (lt_div_iff₀ (by positivity : 0 < (2:ℝ)*m)).mpr
  nlinarith

#print axioms Lsum_mul
#print axioms J_eq
#print axioms J_product
#print axioms J_diff
#print axioms RH_of_V
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real ArithmeticFunction

def qterm (t : ℝ) (k : ℕ) := heat (k*k) t / ((k:ℝ)*k)
def Q (t : ℝ) := ∑' k, qterm t k
def K (t : ℝ) := Q t - Q (2*t)
def U (t : ℝ) (n : ℕ) := V (n*t) / n
def auxWeight (t : ℝ) (n : ℕ) := heat n t / n

theorem auxWeight_product_sum {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ => auxWeight t (p.1*p.2) * (liouville p.2 : ℝ)) := by
  have hh := (heat_sum ht).norm
  have hd := (summable_mul_of_summable_norm hh hh).mul_left (exp t)
  apply Summable.of_norm_bounded hd
  rintro ⟨a,b⟩
  change ‖auxWeight t (a*b) * (liouville b : ℝ)‖ ≤ exp t * (heat a t * heat b t)
  rcases eq_or_ne a 0 with rfl|ha
  · simp only [zero_mul, auxWeight, Nat.cast_zero, div_zero, norm_zero]
    unfold heat
    positivity
  rcases eq_or_ne b 0 with rfl|hb
  · simp only [mul_zero, auxWeight, Nat.cast_zero, div_zero, zero_mul, norm_zero]
    unfold heat
    positivity
  have h1 : 1 ≤ (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have h2 : 1 ≤ (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hp : 1 ≤ ((a*b:ℕ):ℝ) := by rw [Nat.cast_mul]; nlinarith
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (liouville_abs b)).trans ?_
  have hnn : 0 ≤ heat (a*b) t := (exp_pos _).le
  rw [auxWeight, abs_of_nonneg (div_nonneg hnn (Nat.cast_nonneg _))]
  refine (div_le_self hnn hp).trans ?_
  unfold heat
  rw [← Real.exp_add, ← Real.exp_add, Nat.cast_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) ht.le]

theorem U_row (t : ℝ) (n : ℕ) :
    U t n = ∑' b : ℕ, auxWeight t (n*b) * (liouville b : ℝ) := by
  rw [U, V, ← tsum_div_const]
  refine tsum_congr fun b => ?_
  rw [vterm, auxWeight, heat, heat, Nat.cast_mul, show -(b:ℝ)*(n*t) = -((n:ℝ)*b)*t by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem U_sum {t : ℝ} (ht : 0 < t) : Summable (U t) := by
  rw [show U t = fun n => ∑' b : ℕ, auxWeight t (n*b) * (liouville b : ℝ) by
        funext n; exact U_row t n]
  exact (auxWeight_product_sum ht).prod

theorem U_tsum {t : ℝ} (ht : 0 < t) : (∑' n, U t n) = Q t := by
  simp only [U_row]
  rw [square_transfer (auxWeight t) (by simp [auxWeight]) (auxWeight_product_sum ht)]
  simp only [Q, qterm, auxWeight, Nat.cast_mul]

theorem qterm_sum {t : ℝ} (ht : 0 < t) : Summable (qterm t) := by
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^(2:ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
  · unfold qterm heat
    positivity
  · rw [qterm, Real.rpow_two, sq]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) ht.le)) (by positivity)

theorem K_term {a t : ℝ} (ha : 0 < a) (ha' : a < 1/2) (ht : 0 < t) (k : ℕ) :
    |qterm t k - qterm (2*t) k| ≤ (1 / (k:ℝ) ^ (2*(1-a))) * t ^ a := by
  rcases eq_or_ne k 0 with rfl|hk
  · simp only [qterm, Nat.cast_zero, zero_mul, div_zero, sub_zero, abs_zero]
    positivity
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let u := (k:ℝ)*k*t
  have hu : 0 < u := by unfold u; positivity
  have ed : heat (k*k) t = exp (-u) := by rw [heat, Nat.cast_mul]; unfold u; ring_nf
  have ed2 : heat (k*k) (2*t) = exp (-u) * exp (-u) := by
    rw [← Real.exp_add, heat, Nat.cast_mul]; unfold u; ring_nf
  have hle : exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 : 0 ≤ 1 - exp (-u) := by linarith
  have h1 : 1 - exp (-u) ≤ u ^ a := by
    by_cases h : u ≤ 1
    · have hr := Real.rpow_le_rpow_of_exponent_ge hu h (show a ≤ 1 by linarith)
      rw [Real.rpow_one] at hr
      linarith [Real.add_one_le_exp (-u)]
    · linarith [Real.one_le_rpow (le_of_not_ge h) ha.le, Real.exp_pos (-u)]
  rw [qterm, qterm, ed, ed2, ← sub_div, ← mul_one_sub, abs_of_nonneg
    (div_nonneg (mul_nonneg (Real.exp_pos _).le h0) (by positivity))]
  refine (div_le_div_of_nonneg_right ((mul_le_of_le_one_left h0 hle).trans h1)
    (by positivity : 0 ≤ (k:ℝ)*k)).trans ?_
  have he : (k:ℝ) ^ (2*(1-a)) = ((k:ℝ)*k) / ((k:ℝ)*k) ^ a := by
    rw [Real.rpow_mul hk'.le, Real.rpow_two, sq, Real.rpow_sub (by positivity), Real.rpow_one]
  unfold u
  rw [Real.mul_rpow (by positivity : 0 ≤ (k:ℝ)*k) ht.le, he, div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem K_bound {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → |K t| ≤ D * t ^ a := by
  let f (k : ℕ) := 1 / (k:ℝ) ^ (2*(1-a))
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine ⟨∑' k, f k, tsum_nonneg (fun k => by unfold f; positivity),?_⟩
  intro t ht
  have ht' : 0 < 2*t := by positivity
  rw [K, Q, Q, ← (qterm_sum ht).tsum_sub (qterm_sum ht'), ← Real.norm_eq_abs,
      ← tsum_mul_right]
  have hh := ((qterm_sum ht).sub (qterm_sum ht')).norm
  exact (norm_tsum_le_tsum_norm hh).trans <| hh.tsum_le_tsum
    (fun k => by rw [Real.norm_eq_abs]; exact K_term ha ha' ht k) (hs.mul_right _)

def gap (t : ℝ) (n : ℕ) := U t n - U t (n+1)

theorem gap_sums {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => gap t (2*j+1)) (K t) ∧
    HasSum (fun j : ℕ => gap t (2*j+2)) (V t - K t) := by
  have hs := U_sum ht
  have he : Summable (fun j : ℕ => U t (2*j)) :=
    hs.comp_injective (by intro i j hij; change 2*i = 2*j at hij; omega)
  have ho : Summable (fun j : ℕ => U t (2*j+1)) :=
    hs.comp_injective (by intro i j hij; change 2*i+1 = 2*j+1 at hij; omega)
  have hE : (∑' j : ℕ, U t (2*j)) = Q (2*t)/2 := by
    rw [← U_tsum (show 0 < 2*t by positivity), ← tsum_div_const]
    refine tsum_congr fun j => ?_
    rw [U, U, Nat.cast_mul, Nat.cast_ofNat, show 2*(j:ℝ)*t = (j:ℝ)*(2*t) by ring,
        div_div, mul_comm (j:ℝ) 2]
  have hO := tsum_even_add_odd (f := U t) he ho
  rw [hE, U_tsum ht] at hO
  have he' : HasSum (fun j : ℕ => U t (2*j+2)) (Q (2*t)/2) := by
    have hzero : U t (2*0) = 0 := by simp [U]
    rw [he.tsum_eq_zero_add, hzero, zero_add] at hE
    simpa only [mul_add, mul_one] using ((summable_nat_add_iff 1).mpr he).hasSum_iff.mpr hE
  have ho' : HasSum (fun j : ℕ => U t (2*j+1)) (Q t-Q (2*t)/2) :=
    ho.hasSum_iff.mpr (by linarith)
  have ho'' : HasSum (fun j : ℕ => U t (2*j+2+1)) (Q t-Q (2*t)/2-V t) := by
    have hfirst : U t (2*0+1) = V t := by simp [U]
    have hO' := ho'.tsum_eq
    rw [ho.tsum_eq_zero_add, hfirst] at hO'
    have hh := ((summable_nat_add_iff 1).mpr ho).hasSum_iff.mpr (show
      (∑' j : ℕ, U t (2*(j+1)+1)) = Q t-Q (2*t)/2-V t by linarith)
    simpa only [mul_add, mul_one] using hh
  constructor
  · have h := ho'.sub he'
    rw [show Q t-Q (2*t)/2-Q (2*t)/2 = K t by unfold K; ring] at h
    simpa only [gap, Nat.add_assoc, show (1:ℕ)+1=2 by rfl] using h
  · have h := he'.sub ho''
    rw [show Q (2*t)/2-(Q t-Q (2*t)/2-V t) = V t-K t by unfold K; ring] at h
    exact h

#print axioms U_tsum
#print axioms K_bound
#print axioms gap_sums
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset

def major (x : ℝ) := 1 / (√x * (x+1))
def jump (i : ℕ) := 1 / √(2*(i:ℝ)+2)

theorem major_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : major y ≤ major x := by
  unfold major
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (Real.sqrt_le_sqrt hxy) (by linarith) (by linarith) (by positivity)

theorem major_pow {a x : ℝ} (ha : a ≤ 1/2) (hx : 1 ≤ x) :
    x ^ a / (x*(x+1)) ≤ major x := by
  have hp : 0 < x := by linarith
  have hu := Real.rpow_le_rpow_of_exponent_le hx ha
  rw [← Real.sqrt_eq_rpow] at hu
  refine (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ x*(x+1))).trans ?_
  unfold major
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc, Real.mul_self_sqrt hp.le, one_mul]

theorem major_drop {x : ℝ} (hx : 2 < x) :
    major x ≤ 1 / √(x-2) - 1 / √x := by
  have h0 : 0 < x := by linarith
  have h2 : 0 < x-2 := by linarith
  have hp := Real.sqrt_pos.2 h0
  have hq := Real.sqrt_pos.2 h2
  have hh : √(x-2) * √x ≤ x := by
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith : x-2 ≤ x)) hp.le).trans ?_
    rw [Real.mul_self_sqrt h0.le]
  have hdiff : (√x + √(x-2)) * (√x - √(x-2)) = 2 := by
    nlinarith [Real.sq_sqrt h0.le, Real.sq_sqrt h2.le]
  have hc : √(x-2) ≤ (√x - √(x-2)) * (x+1) := by
    apply le_of_mul_le_mul_left _ (add_pos hp hq)
    rw [← mul_assoc, hdiff]
    nlinarith [Real.sq_sqrt h2.le]
  unfold major
  field_simp
  nlinarith

theorem major_sum (N : ℕ) :
    (∑ j ∈ range N, major ((2*j+2:ℕ) : ℝ)) ≤ 27/28 := by
  have h1 : major 2 ≤ 1/4 := by
    unfold major
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]
  have h2 : jump 0 ≤ 5/7 := by
    norm_num [jump]
    rw [← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]
  have hs (i : ℕ) : major ((2*(i+1)+2:ℕ) : ℝ) ≤ jump i - jump (i+1) := by
    unfold jump
    push_cast
    have h := major_drop (show (2:ℝ) < 2*((i:ℝ)+1)+2 by linarith [Nat.cast_nonneg (α := ℝ) i])
    rwa [show (2:ℝ)*((i:ℝ)+1)+2-2=2*(i:ℝ)+2 by ring] at h
  cases N with
  | zero => norm_num
  | succ N =>
    rw [sum_range_succ']
    refine (add_le_add (sum_le_sum (s := range N) (fun i _ => hs i)) (le_refl _)).trans ?_
    rw [sum_range_sub']
    have hn : 0 ≤ jump N := by unfold jump; positivity
    norm_num only [mul_zero, zero_add, Nat.cast_ofNat]
    linarith

theorem major_HasSum {A r : ℝ} (hA : 0 ≤ A) {f : ℕ → ℝ} (hf : HasSum f r)
    (hu : ∀ i, f i ≤ A * major ((2*i+2:ℕ) : ℝ)) : r ≤ A * (27/28) := by
  apply le_of_tendsto hf.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  refine (sum_le_sum (s := range n) (fun i _ => hu i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (major_sum n) hA

theorem pow_rise {a x : ℝ} (ha : a ≤ 1) (hx : 0 < x) :
    (x+1) ^ a - x ^ a ≤ x ^ a / x := by
  have hd : 1 ≤ (x+1)/x := (one_le_div hx).mpr (by linarith)
  have he := Real.rpow_le_rpow_of_exponent_le hd ha
  rw [Real.rpow_one, Real.div_rpow (by linarith) hx.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) hx] at he
  rw [le_div_iff₀ hx]
  linarith

theorem V_rise {a A : ℝ} (ha : a ≤ 1) (hA : 0 ≤ A)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi 0))
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    V (x*t) - V ((x+1)*t) ≤ A * (x^a/x) * t^a := by
  have he := hm (show x*t ∈ Set.Ioi (0:ℝ) from mul_pos hx ht)
    (show (x+1)*t ∈ Set.Ioi (0:ℝ) from mul_pos (by linarith) ht)
    (show x*t ≤ (x+1)*t by linarith)
  simp only [Real.mul_rpow hx.le ht.le, Real.mul_rpow (by positivity : 0 ≤ x+1) ht.le] at he
  have h := mul_le_mul_of_nonneg_left (pow_rise ha hx) (mul_nonneg hA (Real.rpow_nonneg ht.le a))
  linarith

theorem gap_le {a A R t : ℝ} (ha : a ≤ 1/2) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi 0))
    (ht : 0 < t) (n : ℕ) (hn : 1 ≤ n) (hV : V (n*t) ≤ R * (n*t)^a) :
    gap t n ≤ (R+A)*t^a * major n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd := V_rise (show a ≤ 1 by linarith) hA hm hn0 ht
  rw [Real.mul_rpow hn0.le ht.le] at hV
  unfold gap U
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (major_pow ha hn') (by positivity :
    0 ≤ (R+A)*t^a))
  have hr : (n:ℝ) * (V (n*t) - V (((n:ℝ)+1)*t)) ≤ A*(n:ℝ)^a*t^a := by
    refine (mul_le_mul_of_nonneg_left hd hn0.le).trans ?_
    exact le_of_eq (by field_simp)
  field_simp
  rw [mul_comm t ((n:ℝ)+1)]
  linarith

#print axioms major_sum
#print axioms gap_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset

theorem upper_V {a A R d : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hstep : d+(R+A)*(27/28) ≤ R)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi 0))
    (hK : ∀ t : ℝ, 0 < t → |K t| ≤ d*t^a) (t : ℝ) (ht : 0 < t) :
    V t ≤ R*t^a := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/t) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ ht] at hk
  induction k generalizing t with
  | zero =>
    rw [pow_zero, one_mul] at hk
    refine ((le_abs_self _).trans (V_envelope ht)).trans ?_
    exact ((div_le_one ht).mpr hk.le).trans (one_le_mul_of_one_le_of_one_le hR
      (Real.one_le_rpow hk.le ha.le))
  | succ k ih =>
    have hn (i : ℕ) : gap t (2*i+2) ≤ (R+A)*t^a * major ((2*i+2:ℕ) : ℝ) := by
      apply gap_le ha' hA hR0 hm ht _ (by omega)
      have hb : (2:ℝ) ≤ ((2*i+2:ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2*i+2)
      apply ih _ (by positivity)
      rw [pow_succ, mul_assoc] at hk
      exact hk.trans_le <| mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb ht.le) (by positivity)
    have he := major_HasSum (by positivity : 0 ≤ (R+A)*t^a) (gap_sums ht).2 hn
    have hk' := (abs_le.mp (hK t ht)).2
    have hr := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos ht a).le
    linarith

theorem lower_V {a A R d : ℝ} (ha' : a ≤ 1/2)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hstep : d+(R+A)*(27/28) ≤ R)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi 0))
    (hK : ∀ t : ℝ, 0 < t → |K t| ≤ d*t^a)
    (hu : ∀ t : ℝ, 0 < t → V t ≤ R*t^a) (t : ℝ) (ht : 0 < t) :
    -((2*R+A)*t^a) ≤ V t := by
  have hfirst : gap t 1 ≤ (V t+A*t^a)/2 := by
    have hh := V_rise (by linarith : a ≤ 1) hA hm (show (0:ℝ)<1 by norm_num) ht
    norm_num [gap, U] at hh ⊢
    linarith
  have hsum : HasSum (fun j : ℕ => gap t (2*(j+1)+1)) (K t-gap t 1) := by
    simpa only [sum_range_one, mul_zero, zero_add] using
      (hasSum_nat_add_iff' (f := fun i => gap t (2*i+1)) 1).mpr (gap_sums ht).1
  have hn (i : ℕ) : gap t (2*(i+1)+1) ≤ (R+A)*t^a * major ((2*i+2:ℕ) : ℝ) := by
    have hi : 1 ≤ 2*(i+1)+1 := by omega
    refine (gap_le ha' hA hR hm ht _ hi (hu _ (by positivity))).trans ?_
    have hn' : ((2*i+2:ℕ):ℝ) ≤ ((2*(i+1)+1:ℕ):ℝ) := by
      exact_mod_cast (by omega : 2*i+2 ≤ 2*(i+1)+1)
    exact mul_le_mul_of_nonneg_left (major_mono (by positivity) hn') (by positivity)
  have he := major_HasSum (by positivity : 0 ≤ (R+A)*t^a) hsum hn
  have hk' := (abs_le.mp (hK t ht)).1
  have hr := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos ht a).le
  linarith

theorem V_of_one_sided {a C : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hC : 0 < C)
    (hu : ∀ x : ℝ, 0 < x → F x ≤ C * x ^ (a-1)) : VEstimate a := by
  obtain ⟨d,hd,hK⟩ := K_bound ha ha'
  let A := C/a
  let R := 1+28*d+27*A
  have hA : 0 ≤ A := (div_pos hC ha).le
  have hR : 1 ≤ R := by unfold R; linarith
  have hR0 : 0 ≤ R := by linarith
  have hstep : d+(R+A)*(27/28) ≤ R := by unfold R; linarith
  have hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi 0) := majorant_mono ha hu
  have h1 := upper_V ha ha'.le hA hR hstep hm hK
  have h2 := lower_V ha'.le hA hR0 hstep hm hK h1
  refine ⟨2*R+A,fun t ht => abs_le.mpr ⟨h2 t ht,?_⟩⟩
  exact (h1 t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem W_fixed_V {m H : ℕ} (hm : 2 ≤ m) (hw : ∀ h ≥ H, WAt m h) :
    VEstimate (alpha m) := by
  obtain ⟨C,hC,hb⟩ := W_fixed_F hm hw
  obtain ⟨ha,ha'⟩ := alpha_range hm
  apply V_of_one_sided ha ha' hC
  rw [show alpha m - 1 = -nu m by unfold nu; ring]
  exact hb

theorem right_of_W_fixed {m H : ℕ} (hm : 2 ≤ m) (hw : ∀ h ≥ H, WAt m h)
    (s : ℂ) (hs : nu m < s.re) : riemannZeta s ≠ 0 :=
  right_of_V (alpha_range hm).1 (alpha_range hm).2.le (W_fixed_V hm hw) s hs

theorem RH_of_W (hw : W) : RiemannHypothesis := by
  apply RH_of_V
  intro m hm
  obtain ⟨H,_,hH⟩ := hw m hm
  exact W_fixed_V hm hH

#check right_of_W_fixed
#check RH_of_W
#print axioms upper_V
#print axioms lower_V
#print axioms V_of_one_sided
#print axioms right_of_W_fixed
#print axioms RH_of_W
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Filter Finset Set

def pweight (r : ℝ) (i : ℕ) := 1 / ((i:ℝ)+1)^r

theorem pweight_sum {r : ℝ} (hr : 1 < r) : Summable (pweight r) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hr)
  unfold pweight
  simpa only [Nat.cast_add, Nat.cast_one] using h

def sqWeight (i : ℕ) := 1 / (i:ℝ)^(2:ℝ)

theorem sqWeight_sum : Summable sqWeight :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

theorem qterm_bound {t : ℝ} (ht : 0 < t) (i : ℕ) : ‖qterm t i‖ ≤ sqWeight i := by
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ qterm t i by unfold qterm heat; positivity)]
  rw [qterm, sqWeight, Real.rpow_two, sq]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) ht.le)) (by positivity)

theorem Q_bound {t : ℝ} (ht : 0 < t) : Q t ≤ ∑' i, sqWeight i := by
  apply (qterm_sum ht).tsum_le_tsum _ sqWeight_sum
  intro i
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using qterm_bound ht i)

theorem Q_cont : ContinuousOn Q (Ioi 0) := by
  refine continuousOn_tsum (f := fun i t => qterm t i) ?_ sqWeight_sum
    (fun i _ ht => qterm_bound ht i)
  intro i
  unfold qterm heat
  fun_prop

theorem U_tail_step {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n) :
    1 / (((n:ℝ)+1)*t) - 1 / ((n:ℝ)*t) ≤ U t (n+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < ((n:ℝ)+1)*t := by positivity
  rw [U, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (div_le_div_of_nonneg_right (abs_le.mp (V_envelope hp)).1 (by positivity))
  field_simp
  nlinarith

theorem U_truncate {t : ℝ} (ht : 0 < t) (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ range N, U t (i+1)) - 1 / ((N:ℝ)*t) ≤ Q t := by
  have hsum : HasSum (fun i : ℕ => U t (i+1)) (Q t) := by
    have hh := (hasSum_nat_add_iff' (f := U t) 1).mpr ((U_sum ht).hasSum_iff.mpr (U_tsum ht))
    simpa only [sum_range_one, U, Nat.cast_zero, div_zero, sub_zero] using hh
  have h : ∀ n : ℕ, N ≤ n →
      (∑ i ∈ range N, U t (i+1)) - 1 / ((N:ℝ)*t) ≤
      (∑ i ∈ range n, U t (i+1)) - 1 / ((n:ℝ)*t) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith [U_tail_step ht n (hN.trans_le hn)]
  apply ge_of_tendsto hsum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (h n hn).trans (sub_le_self _ (by positivity))

theorem V_dip {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ x ∧ V t < δ := by
  by_contra! hf
  obtain ⟨N,hN,hbig⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop (((∑' i, sqWeight i) + 1 / x) / δ)))).exists
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  let t := x / (N:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : (N:ℝ)*t = x := by unfold t; field_simp
  have hl : δ * (∑ i ∈ range N, 1 / ((i:ℝ)+1)) ≤ ∑ i ∈ range N, U t (i+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast (show i+1 ≤ N from mem_range.mp hi)
    have hh := hf (((i:ℝ)+1)*t) (by positivity)
      ((mul_le_mul_of_nonneg_right hi' ht.le).trans he.le)
    rw [U, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hh (by positivity)
  have h := (U_truncate ht N hN).trans (Q_bound ht)
  rw [he] at h
  have hb := (div_lt_iff₀ hδ).mp hbig
  linarith

theorem V_upper_of_rise {f : ℝ → ℝ} (hf : ∀ x : ℝ, 0 < x → 0 ≤ f x)
    (hm : MonotoneOn (fun x => f x - V x) (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    V t ≤ f t := by
  by_contra! h
  obtain ⟨x,hx,hxt,hs⟩ := V_dip ht (sub_pos.mpr h)
  have hh := hm hx ht hxt
  linarith [hf x hx]

theorem V_upper_sqrt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x : ℝ, 0 < x → -F x ≤ A * x ^ (-(1/2:ℝ)) + B)
    {t : ℝ} (ht : 0 < t) :
    V t ≤ (2*A) * t ^ (1/2:ℝ) + (B+1)*t ^ (3/4:ℝ) := by
  let f (x : ℝ) := (2*A)*x^(1/2:ℝ) + B*x
  have hf (x : ℝ) (hx : 0 < x) : 0 ≤ f x := by unfold f; positivity
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun u => f u - V u) (A*x^(-(1/2:ℝ)) + B - (-F x)) x := by
    have hh := ((((Real.hasDerivAt_rpow_const (p := (1/2:ℝ)) (Or.inl hx.ne')).const_mul
      (2*A)).add ((hasDerivAt_id' x).const_mul B)).sub (hasDerivAt_V hx))
    rw [← mul_assoc, show 2*A*(1/2)=A by ring, show (1/2:ℝ)-1 = -(1/2) by norm_num, mul_one] at hh
    exact hh
  have hm : MonotoneOn (fun x => f x - V x) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => A*x^(-(1/2:ℝ)) + B - (-F x)) (convex_Ioi _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    exact sub_nonneg.mpr (h x (interior_subset hx))
  rcases le_total t 1 with h1|h1
  · refine (V_upper_of_rise hf hm ht).trans (add_le_add le_rfl ?_)
    have hp := Real.rpow_le_rpow_of_exponent_ge ht h1 (show (3/4:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hp
    exact mul_le_mul (by linarith) hp ht.le (by linarith)
  · have hb := (le_abs_self _).trans (V_envelope ht)
    have hh := (div_le_one ht).mpr h1
    have hp := Real.one_le_rpow h1 (by norm_num : 0 ≤ (3/4:ℝ))
    exact (hb.trans hh).trans ((one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ B+1)
      hp).trans (le_add_of_nonneg_left (by positivity)))

#print axioms V_dip
#print axioms V_upper_sqrt
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Set MeasureTheory Filter Finset

def avgK (t : ℝ) := ∫ x in Ioi t, K x / x^2

theorem qterm_diff (t : ℝ) (k : ℕ) :
    qterm t k - qterm (2*t) k =
      exp (-2*((k:ℝ)*k*t)) * (exp ((k:ℝ)*k*t)-1) / ((k:ℝ)*k) := by
  rw [qterm, qterm, heat, heat, Nat.cast_mul, ← sub_div, mul_sub, mul_one, ← Real.exp_add]
  ring_nf

theorem qterm_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 ≤ qterm t k - qterm (2*t) k := by
  rw [qterm_diff]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (by positivity)))) (by positivity)

theorem K_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun k => qterm t k - qterm (2*t) k) (K t) :=
  (qterm_sum ht).hasSum.sub (qterm_sum (by positivity : 0 < 2*t)).hasSum

theorem K_pos {t : ℝ} (ht : 0 < t) : 0 ≤ K t := by
  rw [← (K_series ht).tsum_eq]
  exact tsum_nonneg (qterm_pos ht)

theorem K_many {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : (N:ℝ)^2*x ≤ 2) :
    (N:ℝ) * (exp (-4) * x) ≤ K x := by
  have h : ∀ i ∈ range N, exp (-4) * x ≤ qterm x (i+1) - qterm (2*x) (i+1) := by
    intro i hi
    have hiN : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast (show i+1 ≤ N from mem_range.mp hi)
    have hp : 0 < ((i+1:ℕ):ℝ) := by positivity
    have hnx : ((i+1:ℕ):ℝ) * ((i+1:ℕ):ℝ) * x ≤ 2 := by
      rw [sq] at hN
      exact (mul_le_mul_of_nonneg_right (mul_self_le_mul_self hp.le hiN) hx.le).trans hN
    rw [qterm_diff, le_div_iff₀ (by positivity), mul_assoc, mul_comm x]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (by linarith [Real.add_one_le_exp (((i+1:ℕ):ℝ)*((i+1:ℕ):ℝ)*x)])
      (by positivity) (Real.exp_pos _).le
  have h' := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul] at h'
  have hs := (K_series hx)
  have hh := (hasSum_nat_add_iff' (f := fun k => qterm x k - qterm (2*x) k) 1).mpr hs
  have hh' : HasSum (fun i : ℕ => qterm x (i+1) - qterm (2*x) (i+1)) (K x) := by
    simpa only [sum_range_one, qterm, Nat.cast_zero, zero_mul, div_zero, sub_zero] using hh
  refine h'.trans ?_
  rw [← hh'.tsum_eq]
  exact hh'.summable.sum_le_tsum _ (fun _ _ => qterm_pos hx _)

theorem K_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => K x / x^2) (Ioi t) := by
  let S := ∑' i, sqWeight i
  have hc : ContinuousOn (fun x : ℝ => K x / x^2) (Ioi t) := by
    have h1 := Q_cont.mono (Ioi_subset_Ioi ht.le)
    have h2 : ContinuousOn (fun x => Q (2*x)) (Ioi t) :=
      Q_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => 2*x) (Ioi t))
        (fun _ hx => mul_pos (by norm_num) (ht.trans hx))
    exact (h1.sub h2).div (by fun_prop) (fun _ hx => pow_ne_zero _ (ht.trans hx).ne')
  have hg : IntegrableOn (fun x : ℝ => S*x^(-(2:ℝ))) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) ht).const_mul _
  apply hg.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := ht.trans hx
  have hq : 0 ≤ Q (2*x) := by unfold Q; exact tsum_nonneg (fun i => by unfold qterm heat; positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (K_pos hx') (sq_nonneg _)),
    Real.rpow_neg hx'.le, Real.rpow_two, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((sub_le_self _ hq).trans (Q_bound hx')) (sq_nonneg _)

theorem avgK_lower {t : ℝ} (ht : 0 < t) (N : ℕ) (hN : (N:ℝ)^2*t ≤ 1) :
    (N:ℝ) * (exp (-4)/2) ≤ avgK t := by
  have h1 : t ≤ 2*t := by linarith
  have hb := K_integrable ht
  let C := (N:ℝ) * (exp (-4) / (2*t))
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioc t (2*t)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have he : (N:ℝ) * (exp (-4)/2) = ∫ _x in Ioc t (2*t), C := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le h1, smul_eq_mul]
    unfold C
    field_simp
    ring
  rw [he]
  unfold avgK
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi t)] (fun x => K x / x^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with x hx
    exact div_nonneg (K_pos (ht.trans hx)) (sq_nonneg _)
  refine le_trans ?_ (setIntegral_mono_set hb hnon
    (show Ioc t (2*t) ⊆ Ioi t from Ioc_subset_Ioi_self).eventuallyLE)
  · refine setIntegral_mono_on hc (hb.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
    intro x hx
    have hp := ht.trans hx.1
    have hk := K_many hp N ((mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)).trans
      (by linarith : (N:ℝ)^2 * (2*t) ≤ 2))
    have hh : C ≤ (N:ℝ) * (exp (-4) / x) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hp hx.2)
        (Nat.cast_nonneg N)
    refine hh.trans ?_
    rw [le_div_iff₀ (by positivity)]
    convert! hk using 1
    field_simp

#print axioms K_many
#print axioms avgK_lower
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Set MeasureTheory Filter Finset

def vquot (x : ℝ) := V x / x^2
def uquot (n : ℕ) (x : ℝ) := U x n / x^2
def subavg (t : ℝ) (i : ℕ) :=
  ∫ x in Ioc ((2*(i:ℝ)+1)*t) ((2*(i:ℝ)+2)*t), vquot x

theorem uquot_bound {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ‖uquot n x‖ ≤ (1 / (n:ℝ)^2) * x^(-(3:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [uquot, U, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hn', abs_of_pos (sq_pos_of_pos hx)]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (V_envelope (mul_pos hn' hx)) hn'.le) (sq_nonneg _)) ?_
  rw [Real.rpow_neg hx.le, Real.rpow_ofNat]
  exact le_of_eq (by field_simp)

theorem uquot_int {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (uquot n) (Ioi t) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : ContinuousOn (uquot n) (Ioi t) := by
    intro x hx
    have hp := ht.trans hx
    have hv : ContinuousAt (fun y : ℝ => V (n*y)) x :=
      (hasDerivAt_V (mul_pos hn' hp)).continuousAt.comp (by fun_prop :
        ContinuousAt (fun y : ℝ => (n:ℝ)*y) x)
    exact ((hv.div_const _).div (by fun_prop : ContinuousAt (fun y : ℝ => y^2) x)
      (pow_ne_zero _ hp.ne')).continuousWithinAt
  have hg : IntegrableOn (fun x : ℝ => (1/(n:ℝ)^2)*x^(-(3:ℝ))) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) ht).const_mul _
  apply hg.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact uquot_bound (ht.trans hx) hn

theorem vquot_int {t : ℝ} (ht : 0 < t) : IntegrableOn vquot (Ioi t) := by
  have e : vquot = uquot 1 := by
    funext x
    simp only [vquot, uquot, U, Nat.cast_one, one_mul, div_one]
  rw [e]
  exact uquot_int ht (by norm_num)

theorem uquot_integral (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ x in Ioi t, uquot n x) = ∫ x in Ioi ((n:ℝ)*t), vquot x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← integral_comp_mul_left_Ioi' vquot t hp, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [uquot, vquot, U, div_eq_mul_inv, mul_inv, sq]
  have he := mul_inv_cancel₀ hp.ne'
  linear_combination -V ((n:ℝ)*x)*(n:ℝ)⁻¹*(x⁻¹*x⁻¹) * he

theorem avg_gap_eq {t : ℝ} (ht : 0 < t) (i : ℕ) :
    (∫ x in Ioi t, gap x (2*i+1) / x^2) = subavg t i := by
  have he : (fun x : ℝ => gap x (2*i+1)/x^2) =
      (fun x => uquot (2*i+1) x - uquot (2*i+2) x) := by
    funext x
    rw [gap, sub_div]; rfl
  rw [he, integral_sub (uquot_int ht (by omega : 0 < 2*i+1))
    (uquot_int ht (by omega : 0 < 2*i+2)), uquot_integral t (by omega), uquot_integral t (by omega)]
  push_cast
  have hc : (2*(i:ℝ)+1)*t ≤ (2*(i:ℝ)+2)*t :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  have hh := intervalIntegral.integral_interval_add_Ioi
    (vquot_int (by positivity : 0 < (2*(i:ℝ)+1)*t))
    (vquot_int (by positivity : 0 < (2*(i:ℝ)+2)*t))
  rw [intervalIntegral.integral_of_le hc] at hh
  unfold subavg
  exact sub_eq_of_eq_add hh.symm

theorem avgK_series {t : ℝ} (ht : 0 < t) : HasSum (subavg t) (avgK t) := by
  let f (i : ℕ) (x : ℝ) := gap x (2*i+1) / x^2
  let g (i : ℕ) (x : ℝ) := (2 * pweight 2 i) * x^(-(3:ℝ))
  have hi (i : ℕ) : IntegrableOn (f i) (Ioi t) := by
    have h := (uquot_int ht (by omega : 0 < 2*i+1)).sub (uquot_int ht (by omega : 0 < 2*i+2))
    exact h.congr_fun (fun x _ => by unfold f gap; rw [sub_div]; rfl) measurableSet_Ioi
  have hd (i : ℕ) : ∀ᵐ x ∂volume.restrict (Ioi t), ‖f i x‖ ≤ g i x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' := ht.trans hx
    have hw (n : ℕ) (hn : i+1 ≤ n) :
        ‖uquot n x‖ ≤ pweight 2 i * x^(-(3:ℝ)) := by
      refine (uquot_bound hx' (show 0 < n by omega)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hx' _).le
      rw [pweight, Real.rpow_two]
      have hn' : (i:ℝ)+1 ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn' _)
    have he : f i x = uquot (2*i+1) x - uquot (2*i+2) x := by
      unfold f gap
      rw [sub_div]; rfl
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    unfold g
    linarith [hw (2*i+1) (by omega),hw (2*i+2) (by omega)]
  have hs : Summable (fun i => 2 * pweight 2 i) := (pweight_sum (by norm_num : (1:ℝ)<2)).mul_left 2
  have hg : IntegrableOn (fun x => ∑' i, g i x) (Ioi t) := by
    simp only [g, tsum_mul_right]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) ht).const_mul _
  rw [show subavg t = fun i => ∫ x in Ioi t, f i x by funext i; exact (avg_gap_eq ht i).symm]
  unfold avgK
  refine hasSum_integral_of_dominated_convergence (F := f) g
    (fun i => (hi i).aestronglyMeasurable) hd (Eventually.of_forall (fun x => hs.mul_right _))
    hg ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (gap_sums (ht.trans hx)).1.div_const _

#print axioms avgK_series
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Set MeasureTheory

def ptotal (r : ℝ) := ∑' i, pweight r i

theorem ptotal_nonneg (r : ℝ) : 0 ≤ ptotal r :=
  tsum_nonneg fun i => by unfold pweight; positivity

theorem scaled_power {r x t : ℝ} (hr : 0 < r) (ht : 0 < t) (i : ℕ)
    (hx : (2*(i:ℝ)+1)*t < x) :
    x ^ (-r) ≤ pweight r i * t^(-r) := by
  have h1 : 0 < ((i:ℝ)+1)*t := by positivity
  have h2 : ((i:ℝ)+1)*t ≤ x :=
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i]) ht.le).trans hx.le
  rw [Real.rpow_neg (h1.trans_le h2).le, Real.rpow_neg ht.le, pweight, one_div, ← mul_inv,
    ← Real.mul_rpow (by positivity) ht.le]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1 _)
    (Real.rpow_le_rpow h1.le h2 hr.le)

theorem subavg_upper {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t)
    (hu : ∀ x : ℝ, 0 < x → V x ≤ A * x^(1/2:ℝ) + B * x^(3/4:ℝ)) (i : ℕ) :
    subavg t i ≤ pweight (3/2) i * (A * t^(-(1/2:ℝ))) +
      pweight (5/4) i * (B * t^(-(1/4:ℝ))) := by
  let a := (2*(i:ℝ)+1)*t
  let b := (2*(i:ℝ)+2)*t
  let C := A*(pweight (3/2) i * t^(-(3/2:ℝ))) + B*(pweight (5/4) i * t^(-(5/4:ℝ)))
  have ha : 0 < a := by unfold a; positivity
  have hab : b-a = t := by unfold a b; ring
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioc a b) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hd : ∀ x ∈ Ioc a b, vquot x ≤ C := by
    intro x hx
    have hp := ha.trans hx.1
    refine le_trans (div_le_div_of_nonneg_right (hu x hp) (sq_nonneg x)) ?_
    rw [add_div, mul_div_assoc, mul_div_assoc, ← Real.rpow_two,
      ← Real.rpow_sub hp, ← Real.rpow_sub hp, show (1/2:ℝ)-2 = -(3/2) by norm_num,
      show (3/4:ℝ)-2 = -(5/4) by norm_num]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (scaled_power (by norm_num) ht i hx.1) hA)
      (mul_le_mul_of_nonneg_left (scaled_power (by norm_num) ht i hx.1) hB)
  refine (setIntegral_mono_on ((vquot_int ha).mono_set Ioc_subset_Ioi_self)
    hc measurableSet_Ioc hd).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : a ≤ b), smul_eq_mul, hab]
  have h1 : t^(-(1/2:ℝ)) = t^(-(3/2:ℝ))*t := by
    rw [← Real.rpow_add_one ht.ne', show -(3/2:ℝ)+1 = -(1/2) by norm_num]
  have h2 : t^(-(1/4:ℝ)) = t^(-(5/4:ℝ))*t := by
    rw [← Real.rpow_add_one ht.ne', show -(5/4:ℝ)+1 = -(1/4) by norm_num]
  rw [h1,h2]
  unfold C
  ring

theorem avgK_upper {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t)
    (hu : ∀ x : ℝ, 0 < x → V x ≤ A * x^(1/2:ℝ) + B * x^(3/4:ℝ)) :
    avgK t ≤ ptotal (3/2) * (A * t^(-(1/2:ℝ))) +
      ptotal (5/4) * (B * t^(-(1/4:ℝ))) := by
  have hh := avgK_series ht
  have hs := ((pweight_sum (by norm_num : (1:ℝ)<3/2)).hasSum.mul_right (A*t^(-(1/2:ℝ)))).add
    ((pweight_sum (by norm_num : (1:ℝ)<5/4)).hasSum.mul_right (B*t^(-(1/4:ℝ))))
  unfold ptotal
  rw [← hh.tsum_eq, ← hs.tsum_eq]
  exact hh.summable.tsum_le_tsum (subavg_upper hA hB ht hu) hs.summable

theorem negative_F_necessary {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x : ℝ, 0 < x → -F x ≤ A * x ^ (-(1/2:ℝ)) + B) :
    exp (-4)/2 ≤ ptotal (3/2) * (2*A) := by
  by_contra! hb
  have hδ := sub_pos.mpr hb
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (ptotal (5/4)*(B+1) / (exp (-4)/2 - ptotal (3/2)*(2*A))))
  have hp := (le_max_left _ _).trans_lt hm
  have hs := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hm)) hp
  let t := (m:ℝ)^(-(4:ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hp _
  have hmt : ((m^2:ℕ):ℝ)^2 * t ≤ 1 := by
    rw [Nat.cast_pow]
    unfold t
    rw [Real.rpow_neg hp.le, Real.rpow_ofNat, ← pow_mul, show (2:ℕ)*2=4 by norm_num,
      mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
  have hl := avgK_lower ht (m^2) hmt
  have hu := avgK_upper (by positivity : 0 ≤ 2*A) (by positivity : 0 ≤ B+1) ht
    (fun _ hx => V_upper_sqrt hA hB h hx)
  have he1 : t^(-(1/2:ℝ)) = (m:ℝ)^2 := by
    unfold t
    rw [← Real.rpow_mul hp.le, show -(4:ℝ) * -(1/2) = 2 by norm_num, Real.rpow_two]
  have he2 : t^(-(1/4:ℝ)) = (m:ℝ) := by
    unfold t
    rw [← Real.rpow_mul hp.le, show -(4:ℝ) * -(1/4) = 1 by norm_num, Real.rpow_one]
  rw [Nat.cast_pow] at hl
  rw [he1,he2] at hu
  linarith only [hs,hl,hu]

#print axioms avgK_upper
#print axioms negative_F_necessary
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real DyadicCheck Finset

def negativeSeq (i : ℕ) := -liouvilleSeq i

theorem negative_size (i : ℕ) : |negativeSeq i| ≤ 1 := by
  rw [negativeSeq, abs_neg]
  exact liouville_size i

theorem negative_rows (h n : ℕ) : rows h negativeSeq n = -rows h liouvilleSeq n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [rows_step,rows_step]
    unfold inc pref
    simp_rw [ih, sum_neg_distrib]

theorem negative_slack {r : ℝ} (hr : 3/4 ≤ r) (hr' : r < 1) :
    ∃ h : ℕ, (2:ℝ)^h * (1-r) ≤ 1/2 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        (∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
          rows h negativeSeq (j*2^h-1) ≤ ε * baseRow h (j*2^h-1)) →
        -G r ≤ 56 + ε * (4 * (2:ℝ)^h) := by
  obtain ⟨k,hL,hU⟩ := choose_scale r hr hr'
  refine ⟨k+1,hU,?_⟩
  intro ε he he' hi
  let q : ℕ := 2^(k+1)
  let N := (8*q)*(3*(k+1))
  have qr : (q:ℝ) = (2:ℝ)^(k+1) := by simp [q]
  have hg : -G r = ∑' n : ℕ, r^n * negativeSeq n := by
    simp only [negativeSeq, mul_neg, tsum_neg, G]
  rw [hg, ← qr]
  rw [← qr] at hL hU
  apply slack_transfer q N k rfl rfl r (by linarith) hr' hL hU _ negative_size ε he he'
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

def lowerSamples (c : ℝ) (H : ℕ) : Prop :=
  ∀ h ≥ H, ∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
     -(D h (j*2^h) : ℝ) ≤ (c / √((2:ℝ)^h)) * (B h (j*2^h) : ℝ)

theorem negative_scale {c r : ℝ} {H : ℕ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hl : lowerSamples c H) (hr : 3/4 ≤ r) (hr' : r < 1) :
    ∃ h : ℕ, (2:ℝ)^h * (1-r) ≤ 1/2 ∧
      -G r ≤ 56 + 4 * (2:ℝ)^H + (4*c) * √((2:ℝ)^h) := by
  obtain ⟨h,hu,hs⟩ := negative_slack hr hr'
  refine ⟨h,hu,?_⟩
  have hq : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hq' : 0 < (2:ℝ)^h := by positivity
  by_cases hi : H ≤ h
  · have hd : 1 ≤ √((2:ℝ)^h) := by
      simpa using Real.sqrt_le_sqrt hq
    have he := hs (c / √((2:ℝ)^h)) (by positivity)
      ((div_le_one (by positivity)).mpr (hc'.trans hd))
    have hh : -G r ≤ 56 + (c / √((2:ℝ)^h)) * (4 * (2:ℝ)^h) := by
      apply he
      intro j hj hj'
      have hjp : 0 < j := by omega
      obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero
        (by positivity : j*2^h ≠ 0)
      have hb := hl h hi j hj hj'
      rw [hi', D_cast, B_cast] at hb
      rw [hi', Nat.succ_sub_one, negative_rows]
      exact hb
    have hmul : (c / √((2:ℝ)^h)) * (4 * (2:ℝ)^h) = 4*c * √((2:ℝ)^h) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination -4*c * Real.sq_sqrt hq'.le
    rw [hmul] at hh
    linarith [show 0 ≤ (2:ℝ)^H by positivity]
  · have he := hs 1 zero_le_one le_rfl
    have hh : -G r ≤ 56 + 1 * (4 * (2:ℝ)^h) := by
      apply he
      intro j _ _
      rw [one_mul]
      exact rows_order _ (fun _ => 1) (fun i => (le_abs_self _).trans (negative_size i)) h _
    have hlim := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge hi : h ≤ H)
    linarith [show 0 ≤ 4*c*√((2:ℝ)^h) by positivity]

theorem lowerSamples_F {c : ℝ} {H : ℕ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hl : lowerSamples c H) (x : ℝ) (hx : 0 < x) :
    -F x ≤ (4*c) * x^(-(1/2:ℝ)) + (56 + 4 * (2:ℝ)^H) := by
  by_cases hs : x ≤ 1/4
  · have hr := Real.exp_pos (-x)
    have hr' := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
    have hd : 3/4 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    obtain ⟨k,hu,hg⟩ := negative_scale hc hc' hl hd hr'
    have hgap : x/2 ≤ 1 - Real.exp (-x) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hr.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
      nlinarith [mul_le_mul_of_nonneg_right hd hx.le]
    have hk : (2:ℝ)^k ≤ x⁻¹ := by
      rw [← one_div, le_div_iff₀ hx]
      linarith [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (2:ℝ)^k)]
    have hp := Real.sqrt_le_sqrt hk
    rw [Real.sqrt_eq_rpow x⁻¹, ← Real.rpow_neg_eq_inv_rpow] at hp
    rw [F, ← mul_neg]
    refine (mul_le_mul_of_nonneg_left hg hr.le).trans ?_
    refine (mul_le_of_le_one_left (by positivity) hr'.le).trans ?_
    rw [add_comm (4*c * _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))
  · have hl' : 1 / x ≤ 4 := by rw [div_le_iff₀ hx]; linarith
    have hh := (neg_le_abs (F x)).trans ((F_envelope hx).trans hl')
    linarith [show 0 ≤ 4*c*x^(-(1/2:ℝ)) by positivity,
      show 0 ≤ (2:ℝ)^H by positivity]

def sampleConstant := exp (-4) / (32 * (ptotal (3/2)+1))

theorem negative_samples_explicit :
    0 < sampleConstant ∧ ∀ H : ℕ, ∃ h ≥ H, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 24*h ∧
      (D h (j*2^h) : ℝ) < -(sampleConstant / √((2:ℝ)^h)) * (B h (j*2^h) : ℝ) := by
  let P := ptotal (3/2)
  have hp : 0 ≤ P := ptotal_nonneg _
  let c := exp (-4) / (32 * (P+1))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := by
    unfold c
    rw [div_le_one (by positivity)]
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-4:ℝ) ≤ 0)]
  change 0 < c ∧ ∀ H : ℕ, ∃ h ≥ H, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 24*h ∧
    (D h (j*2^h) : ℝ) < -(c / √((2:ℝ)^h)) * (B h (j*2^h) : ℝ)
  refine ⟨hc,?_⟩
  intro H
  by_contra! hb
  have hl : lowerSamples c H := by
    intro h hh j hj hj'
    have hf := hb h hh j hj hj'
    linarith
  have hn := negative_F_necessary (by positivity : 0 ≤ 4*c)
    (by positivity : 0 ≤ 56 + 4*(2:ℝ)^H) (lowerSamples_F hc.le hc' hl)
  have he : c * (32 * (P+1)) = exp (-4) := div_mul_cancel₀ _ (by positivity)
  change exp (-4)/2 ≤ P * (2*(4*c)) at hn
  nlinarith [Real.exp_pos (-4)]

theorem negative_samples :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, ∃ h ≥ H, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 24*h ∧
      (D h (j*2^h) : ℝ) < -(c / √((2:ℝ)^h)) * (B h (j*2^h) : ℝ) :=
  ⟨sampleConstant,negative_samples_explicit⟩

#check negative_samples_explicit
#check negative_samples
#print axioms negative_slack
#print axioms lowerSamples_F
#print axioms negative_samples_explicit
#print axioms negative_samples
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Filter Set MeasureTheory
open scoped FourierTransform Topology ContDiff SchwartzMap

def osc (t x : ℝ) := Complex.exp (↑(-2 * π * x * t) * Complex.I)

theorem fourier_osc (f : ℝ → ℂ) (t : ℝ) :
    𝓕 f t = ∫ x, osc t x * f x := by
  simp only [Real.fourier_real_eq_integral_exp_smul, osc, smul_eq_mul]

theorem osc_affine (u t y : ℝ) {R : ℝ} (hR : 0 < R) :
    osc t y = osc (-(R*u)) t * osc (R*t) (u+y/R) := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hp : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp
  ring

theorem fourier_affine (g : ℝ → ℂ) (u t : ℝ) {R : ℝ} (hR : 0 < R) :
    𝓕 (fun x => g (u + x/R)) t = (R:ℂ) * (osc (-(R*u)) t * 𝓕 g (R*t)) := by
  rw [fourier_osc, fourier_osc]
  let f (x : ℝ) := osc (R*t) x * g x
  calc
    _ = ∫ x, osc (-(R*u)) t * f (u + x/R) := by
      congr 1
      funext x
      rw [osc_affine u t x hR, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_div (fun x => f (u+x)) R,
        integral_add_left_eq_self f u, abs_of_pos hR, Complex.real_smul]
      exact mul_left_comm _ _ _

theorem fourier_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf hg

def localAvg (k f : ℝ → ℂ) (R u : ℝ) := ∫ x, k x * f (u+x/R)

theorem pair_localAvg {φ g : ℝ → ℂ} (hφ : Integrable φ) (hg : Integrable g)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    localAvg (𝓕 φ) g R u =
      (R:ℂ) * 𝓕 (fun t => φ t * 𝓕 g (R*t)) (-(R*u)) := by
  have hh : Integrable (fun x => g (u+x/R)) := (hg.comp_add_left u).comp_div hR.ne'
  rw [localAvg, fourier_swap hφ hh, fourier_osc (fun t => φ t * 𝓕 g (R*t)), ← integral_const_mul]
  congr 1
  funext t
  rw [fourier_affine g u t hR]
  ring

theorem continuous_spectral_pair {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {J : ℝ → ℝ → ℂ} (hJ : Continuous (Function.uncurry J)) (R u : ℝ) :
    Continuous (fun a => 𝓕 (fun t => φ t * J a (R*t)) (-(R*u))) := by
  let f (a t : ℝ) := osc (-(R*u)) t * (φ t * J a (R*t))
  have h : Continuous (Function.uncurry f) := by
    have hj : Continuous (fun z : ℝ × ℝ => J z.1 (R*z.2)) :=
      hJ.comp (by fun_prop : Continuous (fun z : ℝ × ℝ => (z.1,R*z.2)))
    change Continuous (fun z : ℝ × ℝ => osc (-(R*u)) z.2 * (φ z.2 * J z.1 (R*z.2)))
    exact (by unfold osc; fun_prop : Continuous (fun z : ℝ × ℝ => osc (-(R*u)) z.2)).mul
      ((hc.comp continuous_snd).mul hj)
  have he (a : ℝ) : 𝓕 (fun t => φ t * J a (R*t)) (-(R*u)) =
      ∫ t in tsupport φ, f a t := by
    rw [fourier_osc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous h hs

theorem boundary_localAvg {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hk : Integrable (𝓕 φ)) {f : ℝ → ℂ} {g J : ℝ → ℝ → ℂ}
    (hg : ∀ a : ℝ, 0 < a → Integrable (g a))
    (hb : ∀ a : ℝ, 0 < a → ∀ x, ‖g a x‖ ≤ 1)
    (hl : ∀ x, Tendsto (fun a => g a x) (𝓝[>] (0:ℝ)) (𝓝 (f x)))
    (hJ : Continuous (Function.uncurry J))
    (he : ∀ a : ℝ, 0 < a → ∀ t, 𝓕 (g a) t = J a t)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    localAvg (𝓕 φ) f R u = (R:ℂ) * 𝓕 (fun t => φ t * J 0 (R*t)) (-(R*u)) := by
  have h1 : Tendsto (fun a => localAvg (𝓕 φ) (g a) R u) (𝓝[>] (0:ℝ))
      (𝓝 (localAvg (𝓕 φ) f R u)) := by
    unfold localAvg
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hk.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have hi : Integrable (fun x => g a (u+x/R)) := ((hg a ha).comp_add_left u).comp_div hR.ne'
      exact hk.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      apply Eventually.of_forall
      intro x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb a ha _)
    · exact Eventually.of_forall (fun x => tendsto_const_nhds.mul (hl _))
  have h2 := ((continuous_spectral_pair hc hs hJ R u).continuousAt
    (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_nhds_unique h1 ((tendsto_const_nhds (x := (R:ℂ))).mul h2 |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [pair_localAvg (hc.integrable_of_hasCompactSupport hs) (hg a ha) hR u]
  simp only [he a ha]

theorem boundary_avg_tendsto {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hk : Integrable (𝓕 φ)) {f : ℝ → ℂ} {g J : ℝ → ℝ → ℂ}
    (hg : ∀ a : ℝ, 0 < a → Integrable (g a))
    (hb : ∀ a : ℝ, 0 < a → ∀ x, ‖g a x‖ ≤ 1)
    (hl : ∀ x, Tendsto (fun a => g a x) (𝓝[>] (0:ℝ)) (𝓝 (f x)))
    (hJ : Continuous (Function.uncurry J))
    (he : ∀ a : ℝ, 0 < a → ∀ t, 𝓕 (g a) t = J a t)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (localAvg (𝓕 φ) f R) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => -(R*u)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hR).mpr tendsto_id)).mono_right
      atBot_le_cocompact
  have hh := (Real.zero_at_infty_fourier (fun t => φ t * J 0 (R*t))).comp ht
  have hh' := (tendsto_const_nhds (x := (R:ℂ))).mul hh
  rw [mul_zero] at hh'
  exact hh'.congr' (Eventually.of_forall (fun u => (boundary_localAvg hc hs hk hg hb hl hJ he hR u).symm))

#print axioms boundary_avg_tendsto
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Filter Set MeasureTheory
open scoped FourierTransform Topology ContDiff SchwartzMap

theorem kernel_exists :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ HasCompactSupport φ ∧ Integrable (𝓕 φ) ∧
      Integrable (fun x : ℝ => ‖x‖ * ‖𝓕 φ x‖) ∧ (∫ x, 𝓕 φ x) = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ (x : ℝ) := (b x : ℂ)
  have hs : HasCompactSupport φ :=
    b.hasCompactSupport.comp_left (show ((0:ℝ):ℂ)=0 by simp)
  have hcd : ContDiff ℝ ∞ φ := by
    have hh : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    exact hh.comp b.contDiff
  let χ : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hcd
  have hχ : Integrable (𝓕 φ) := (𝓕 χ).integrable
  have hχ' : Integrable (fun x : ℝ => ‖x‖ * ‖𝓕 φ x‖) := by
    have h := SchwartzMap.integrable_pow_mul volume (𝓕 χ) 1
    simp only [pow_one] at h
    exact h
  refine ⟨φ, hcd.continuous, hs, hχ, hχ', ?_⟩
  have hi := (hcd.continuous.integrable_of_hasCompactSupport hs).fourierInv_fourier_eq hχ
    (hcd.continuous.continuousAt (x := 0))
  have h0 : φ 0 = 1 := by
    unfold φ
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  rw [h0, Real.fourierInv_eq_fourier_neg, neg_zero, fourier_osc] at hi
  simpa [osc] using hi

theorem localAvg_error {k f : ℝ → ℂ} (hk : Integrable k)
    (hm : Integrable (fun x : ℝ => ‖x‖ * ‖k x‖)) (hk1 : (∫ x, k x) = 1)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hv : ∀ x y : ℝ, ‖f y - f x‖ ≤ 2*‖y-x‖ + exp (-x))
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    ‖localAvg k f R u - f u‖ ≤ (2/R) * (∫ x : ℝ, ‖x‖ * ‖k x‖) +
      exp (-u) * (∫ x : ℝ, ‖k x‖) := by
  have hi : Integrable (fun x => k x * f (u+x/R)) := by
    apply hk.norm.mono' (hk.aestronglyMeasurable.mul
      (hf.comp (by fun_prop : Measurable (fun x : ℝ => u+x/R))).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖k x * f (u+x/R)‖ ≤ ‖k x‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have he : (∫ x, k x * f u) = f u := by rw [integral_mul_const,hk1,one_mul]
  have h1 := hm.const_mul (2/R)
  have h2 := hk.norm.const_mul (exp (-u))
  rw [localAvg, ← he, ← integral_sub hi (hk.mul_const _), ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  apply norm_integral_le_of_norm_le (h1.add h2)
  apply Eventually.of_forall
  intro x
  rw [← mul_sub, norm_mul]
  have h := hv u (u+x/R)
  rw [add_sub_cancel_left, norm_div, Real.norm_of_nonneg hR.le] at h
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply]
  ring

theorem boundary_decay {f : ℝ → ℂ} {g J : ℝ → ℝ → ℂ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hv : ∀ x y : ℝ, ‖f y - f x‖ ≤ 2*‖y-x‖ + exp (-x))
    (hg : ∀ a : ℝ, 0 < a → Integrable (g a))
    (hb' : ∀ a : ℝ, 0 < a → ∀ x, ‖g a x‖ ≤ 1)
    (hl : ∀ x, Tendsto (fun a => g a x) (𝓝[>] (0:ℝ)) (𝓝 (f x)))
    (hJ : Continuous (Function.uncurry J))
    (he : ∀ a : ℝ, 0 < a → ∀ t, 𝓕 (g a) t = J a t) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨φ,hc,hs,hk,hm,hk1⟩ := kernel_exists
  let M := ∫ x : ℝ, ‖x‖ * ‖𝓕 φ x‖
  let P := ∫ x : ℝ, ‖𝓕 φ x‖
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun R : ℝ => (2/R)*M) atTop (𝓝 0) := by
    simpa only [zero_mul, id_eq] using
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_id (α := ℝ))).mul_const M
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hsmall.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by linarith)))).exists
  have hbig : Tendsto (fun u => exp (-u)*P) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_exp_neg_atTop_nhds_zero.mul_const P
  have hh := boundary_avg_tendsto hc hs hk hg hb' hl hJ he hR
  filter_upwards [hbig.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by linarith)),
    (Metric.tendsto_nhds.mp hh) (ε/3) (by linarith)] with u hu huv
  rw [dist_zero_right] at huv ⊢
  have hrel := localAvg_error hk hm hk1 hf hb hv hR u
  have hnorm := norm_sub_norm_le (f u) (localAvg (𝓕 φ) f R u)
  rw [norm_sub_rev] at hnorm
  change (2/R)*M < ε/3 at hR'
  change exp (-u)*P < ε/3 at hu
  change ‖localAvg (𝓕 φ) f R u - f u‖ ≤ (2/R)*M + exp (-u)*P at hrel
  linarith

#print axioms kernel_exists
#print axioms localAvg_error
#print axioms boundary_decay
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Set MeasureTheory Filter ArithmeticFunction
open scoped Topology FourierTransform

def partialL (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)
def profileR (x : ℝ) := exp (-x) * partialL ⌊exp x⌋₊
def profile (x : ℝ) := (profileR x : ℂ)
def damping (a x : ℝ) := (exp (-a*x) : ℂ) * profile x

theorem partialL_zero : partialL 0 = 0 := by simp [partialL]

theorem partialL_succ (n : ℕ) : partialL (n+1) = partialL n + (liouville (n+1) : ℝ) := by
  rw [partialL, Finset.sum_Icc_succ_top (by omega), partialL]

theorem partialL_D (n : ℕ) : partialL n = (D 1 n : ℝ) := by
  induction n with
  | zero => simp [partialL_zero, D]
  | succ n ih =>
    rw [partialL_succ, ih, liouville_succ]
    have he : D 1 (n+1) = D 1 n + D 0 (n+1) := Finset.sum_range_succ _ _
    rw [he, Int.cast_add]
    congr 1
    exact (D_cast 0 n).symm

theorem partialL_diff {n m : ℕ} (h : n ≤ m) :
    |partialL m - partialL n| ≤ (m:ℝ) - (n:ℝ) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [partialL_succ, add_sub_right_comm, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    linarith [liouville_abs (m+1)]

theorem partialL_bound (n : ℕ) : |partialL n| ≤ (n:ℝ) := by
  simpa only [partialL_zero, Nat.cast_zero, sub_zero] using partialL_diff (Nat.zero_le n)

theorem profile_meas : Measurable profile := by
  have h : Measurable (fun x : ℝ => partialL ⌊exp x⌋₊) :=
    (measurable_of_countable partialL).comp (by fun_prop : Measurable (fun x : ℝ => ⌊exp x⌋₊))
  exact Complex.continuous_ofReal.measurable.comp ((by fun_prop :
    Measurable (fun x : ℝ => exp (-x))).mul h)

theorem profile_zero {x : ℝ} (hx : x < 0) : profile x = 0 := by
  have h : ⌊exp x⌋₊ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    ((Nat.floor_lt_one (exp_pos x).le).mpr (Real.exp_lt_one_iff.mpr hx)))
  simp only [profile, profileR, h, partialL_zero, mul_zero, Complex.ofReal_zero]

theorem profile_bound (x : ℝ) : ‖profile x‖ ≤ 1 := by
  rw [profile, Complex.norm_real, Real.norm_eq_abs, profileR, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((partialL_bound _).trans (Nat.floor_le (exp_pos _).le))
    (exp_pos _).le).trans ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem profile_step {x y : ℝ} (h : x ≤ y) :
    |profileR y - profileR x| ≤ 2*(y-x) + exp (-y) := by
  have hx := (exp_pos x).le
  have hy := (exp_pos y).le
  have hfloor := partialL_diff (Nat.floor_mono (Real.exp_le_exp.mpr h))
  have hu := (partialL_bound _).trans (Nat.floor_le hx)
  have hv : |partialL ⌊exp y⌋₊ - partialL ⌊exp x⌋₊| ≤ exp y - exp x + 1 := by
    linarith [Nat.floor_le hy, Nat.lt_floor_add_one (exp x)]
  have he : 0 ≤ exp (-x) - exp (-y) := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hid : profileR y - profileR x =
      exp (-y) * (partialL ⌊exp y⌋₊ - partialL ⌊exp x⌋₊) -
      (exp (-x) - exp (-y)) * partialL ⌊exp x⌋₊ := by unfold profileR; ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg he]
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
    (mul_le_mul_of_nonneg_left hu he)).trans ?_
  have h1 : exp (-x)*exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : exp (-y)*exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : -y+x+1 ≤ exp (-y)*exp x := by rw [← Real.exp_add]; exact Real.add_one_le_exp _
  linarith only [h1,h2,h3]

theorem profile_diff (x y : ℝ) : ‖profile y - profile x‖ ≤ 2*‖y-x‖ + exp (-x) := by
  rw [profile, profile, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (profile_step h).trans (add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith)))
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [profile_step h]

theorem damping_bound {a : ℝ} (ha : 0 < a) (x : ℝ) : ‖damping a x‖ ≤ 1 := by
  by_cases hx : 0 ≤ x
  · rw [damping, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_one₀ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx))
      (norm_nonneg _) (profile_bound _)
  · simp [damping, profile_zero (lt_of_not_ge hx)]

theorem damping_limit (x : ℝ) :
    Tendsto (fun a => damping a x) (𝓝[>] (0:ℝ)) (𝓝 (profile x)) := by
  have hc : Continuous (fun a => damping a x) := by unfold damping; fun_prop
  simpa only [damping, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
    (hc.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto

theorem damping_int {a : ℝ} (ha : 0 < a) : Integrable (damping a) := by
  have hm : Measurable (damping a) :=
    (by fun_prop : Measurable (fun x : ℝ => (exp (-a*x):ℂ))).mul profile_meas
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0:ℝ))
  have hi' : IntegrableOn (damping a) (Ioi 0) := by
    apply hi.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [damping, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (profile_bound _)
  have he : (Ici 0).indicator (damping a) = damping a := by
    funext x
    by_cases hx : x ∈ Ici (0:ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,damping,profile_zero (lt_of_not_ge hx),mul_zero]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Ici).mpr (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi')

#print axioms partialL_D
#print axioms profile_diff
#print axioms damping_int
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter MeasureTheory ArithmeticFunction Set Asymptotics
open scoped Topology FourierTransform Real

def lineArg (a t : ℝ) : ℂ := 1 + (|a|:ℝ) + (2:ℂ)*Real.pi*t*Complex.I
def boundaryValue (a t : ℝ) : ℂ :=
  let z := lineArg a t
  riemannZeta (2*z) * (z-1) / (regularZeta z * z)
def cutInt (s : ℂ) (y : ℝ) := (partialL ⌊y⌋₊ : ℂ) * (y:ℂ)^(-(s+1))

theorem lineArg_re (a t : ℝ) : (lineArg a t).re = 1+|a| := by
  simp [lineArg, Complex.mul_re, Complex.mul_im]

theorem regularZeta_ne_line {s : ℂ} (hs : 1 ≤ s.re) : regularZeta s ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rcases eq_or_ne s 1 with rfl|h1
  · simp [regularZeta]
  rw [regularZeta_eq h0 h1]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

theorem boundary_cont : Continuous (Function.uncurry boundaryValue) := by
  let z (p : ℝ × ℝ) := lineArg p.1 p.2
  have hz : Continuous z := by unfold z lineArg; fun_prop
  have h1 (p) : 1 ≤ (z p).re := by
    unfold z
    rw [lineArg_re]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have h2 (p) : z p ≠ 0 := Complex.ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one (h1 p))
  have h3 (p) : 2*z p ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    rw [two_mul, Complex.add_re, Complex.one_re] at h
    linarith [h1 p]
  have hr : Continuous (fun p => regularZeta (z p)) :=
    continuous_iff_continuousAt.mpr fun p => (regularZeta_diff (h2 p)).continuousAt.comp hz.continuousAt
  let g := fun p => 2*z p
  have hg : Continuous g := hz.const_mul 2
  have hζ : Continuous (riemannZeta ∘ g) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta (show g p ≠ 1 from h3 p)).continuousAt.comp hg.continuousAt
  exact (hζ.mul (hz.sub continuous_const)).div (hr.mul hz)
    (fun p => mul_ne_zero (regularZeta_ne_line (h1 p)) (h2 p))

theorem Lsum_integral {s : ℂ} (hs : 1 < s.re) :
    Lsum s = s * ∫ y in Ioi (1:ℝ), cutInt s y := by
  let c (n : ℕ) := (liouville n : ℂ)
  have hc0 : c 0 = 0 := by simp [c]
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    unfold c
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact liouville_abs _
  have ho : (fun n => ∑ k ∈ Finset.Icc 1 n, ‖c k‖) =O[atTop] fun n => (n:ℝ)^(1:ℝ) := by
    apply isBigO_of_le
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),
      Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum (s := Finset.Icc 1 n) (fun k _ => hc k)).trans ?_
    simp [Nat.card_Icc]
  have he : Lsum s = LSeries c s := by
    unfold Lsum LSeries
    refine tsum_congr fun i => ?_
    rw [LSeries.term_def₀ hc0, Complex.cpow_neg, one_div, mul_comm]
  rw [he, LSeries_eq_mul_integral' c zero_le_one hs ho]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [cutInt, partialL, Complex.ofReal_sum, Complex.ofReal_intCast, c]

theorem cutInt_exp {a : ℝ} (ha : 0 < a) (t x : ℝ) :
    Real.exp x • cutInt (lineArg a t) (Real.exp x) = osc t x * damping a x := by
  have hp := Real.exp_pos x
  have hh : Complex.log (Real.exp x : ℂ) = (x:ℂ) := by
    rw [← Complex.ofReal_log hp.le, Real.log_exp]
  rw [Complex.real_smul, cutInt, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    hh, damping, profile, profileR, Complex.ofReal_mul, osc,
    Complex.ofReal_exp x, Complex.ofReal_exp (-a*x), Complex.ofReal_exp (-x)]
  rw [mul_comm (partialL _ : ℂ), ← mul_assoc, ← Complex.exp_add]
  rw [← mul_assoc (Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I)), ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [lineArg, abs_of_pos ha]
  push_cast
  ring

theorem lineArg_gt {a : ℝ} (ha : 0 < a) (t : ℝ) : 1 < (lineArg a t).re := by
  rw [lineArg_re, abs_of_pos ha]
  linarith

theorem Lsum_fourier {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Lsum (lineArg a t) = lineArg a t * 𝓕 (damping a) t := by
  have he := integral_comp_exp_Ioi (cutInt (lineArg a t)) 0
  rw [Real.exp_zero] at he
  rw [Lsum_integral (lineArg_gt ha t), ← he, fourier_osc]
  simp_rw [cutInt_exp ha t]
  have hh : (∫ x in Ici 0, osc t x * damping a x) = ∫ x, osc t x * damping a x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    simp [damping, profile_zero (lt_of_not_ge hx)]
  rw [integral_Ici_eq_integral_Ioi] at hh
  rw [hh]

theorem profile_boundary (a : ℝ) (ha : 0 < a) (t : ℝ) :
    𝓕 (damping a) t = boundaryValue a t := by
  have hs := lineArg_gt ha t
  have h0 : lineArg a t ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  have h1 : lineArg a t ≠ 1 := by rintro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hh := Lsum_mul hs
  rw [Lsum_fourier ha t] at hh
  unfold boundaryValue
  dsimp only
  rw [eq_div_iff (mul_ne_zero (regularZeta_ne_line hs.le) h0), regularZeta_eq h0 h1, ← hh]
  ring

theorem profile_decay : Tendsto profile atTop (𝓝 0) :=
  boundary_decay profile_meas profile_bound profile_diff (g := damping) (J := boundaryValue)
    (fun _ ha => damping_int ha) (fun _ ha => damping_bound ha)
    damping_limit boundary_cont profile_boundary

#check profile_decay
#print axioms Lsum_integral
#print axioms Lsum_fourier
#print axioms profile_boundary
#print axioms profile_decay
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Filter DyadicCheck Finset
open scoped Topology

theorem liouville_mean_zero :
    Tendsto (fun n : ℕ => (D 1 n : ℝ) / (n:ℝ)) atTop (𝓝 0) := by
  have ht := (profile_decay.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).norm
  rw [norm_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, profile, Complex.norm_real, profileR, Real.exp_neg,
    Real.exp_log hp, Nat.floor_natCast, partialL_D, div_eq_inv_mul]

theorem D_first_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(D 1 n : ℝ)| ≤ ε * n + C := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp liouville_mean_zero) ε hε)
  refine ⟨M, Nat.cast_nonneg _, ?_⟩
  intro n
  rcases le_total n M with h|h
  · have hn := partialL_bound n
    rw [partialL_D] at hn
    exact (hn.trans (Nat.cast_le.mpr h)).trans (le_add_of_nonneg_left (by positivity))
  · rcases eq_or_ne n 0 with rfl|hn
    · simp [D]
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have he := hM n h
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at he
    exact he.le.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem baseRow_step (h i : ℕ) :
    baseRow (h+1) i = ∑ k ∈ range (i+1), baseRow h k := by
  rw [baseRow, rows_step]
  rfl

theorem D_lift_linear {ε C : ℝ}
    (hf : ∀ n : ℕ, |(D 1 n : ℝ)| ≤ ε * n + C) (h i : ℕ) :
    |rows (h+1) liouvilleSeq i| ≤ ε * baseRow (h+1) i + C * baseRow h i := by
  induction h generalizing i with
  | zero =>
    rw [← D_cast, base_choose, Nat.choose_one_right, show baseRow 0 i = 1 from rfl, mul_one]
    exact hf (i+1)
  | succ h ih =>
    rw [rows_step, baseRow_step (h+1), baseRow_step h i]
    unfold inc pref
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ih k)

theorem square_le_two_pow (h : ℕ) (hh : 4 ≤ h) : (h:ℝ)^2 ≤ (2:ℝ)^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ (2:ℝ) n]
    nlinarith [sq_nonneg ((n:ℝ)-4)]

theorem baseRow_pos (h i : ℕ) : 0 < baseRow h i := by
  rw [base_choose]
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem base_ratio_small {C ε : ℝ} (hε : 0 < ε) (h i : ℕ)
    (hh : 4 ≤ h+1) (hc : C/ε ≤ ((h+1:ℕ):ℝ)) (hi : 2^(h+1) ≤ i+1) :
    C * baseRow h i ≤ ε * baseRow (h+1) i := by
  have he : C * ((h:ℝ)+1) ≤ ε * ((i:ℝ)+h+1) := by
    have h1 := (div_le_iff₀ hε).mp hc
    have h2 := square_le_two_pow (h+1) hh
    have h3 : (2:ℝ)^(h+1) ≤ (i:ℝ)+1 := by exact_mod_cast hi
    rw [Nat.cast_succ] at h1 h2
    have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (h:ℝ)+1 by positivity)
    have hz : ((h:ℝ)+1)^2 ≤ (i:ℝ)+h+1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
    linarith [mul_le_mul_of_nonneg_left hz hε.le]
  apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+h+1 by positivity)
  have hm := mul_le_mul_of_nonneg_right he (baseRow_pos (h+1) i).le
  have hr := congrArg (fun x : ℝ => C*x) (baseRatio h i)
  linarith only [hm,hr]

theorem dyadic_decay :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ)| ≤ ε * (B h N : ℝ) := by
  intro ε hε
  obtain ⟨C,_,hf⟩ := D_first_bound (half_pos hε)
  obtain ⟨M,hM⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨max 4 M, by omega, ?_⟩
  intro h hh N hN
  have hp : 0 < N := (show 0 < 2^h by positivity).trans_le hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hc : C/(ε/2) ≤ ((k+1:ℕ):ℝ) := hM.le.trans (Nat.cast_le.mpr (by omega))
  have hl := base_ratio_small (half_pos hε) k i (by omega) hc hN
  rw [D_cast,B_cast]
  exact (D_lift_linear hf k i).trans (by linarith)

theorem dyadic_decay_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ) / (B h N : ℝ)| ≤ ε := by
  intro ε hε
  obtain ⟨H,hH,hh⟩ := dyadic_decay ε hε
  refine ⟨H,hH,?_⟩
  intro h hi N hN
  have hp : 0 < N := (show 0 < 2^h by positivity).trans_le hN
  have hb : 0 < (B h N : ℝ) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [B_cast]
    exact baseRow_pos _ _
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
  exact hh h hi N hN

#check liouville_mean_zero
#check dyadic_decay
#check dyadic_decay_ratio
#print axioms liouville_mean_zero
#print axioms D_lift_linear
#print axioms dyadic_decay
#print axioms dyadic_decay_ratio
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology

def RightFree (b : ℝ) := ∀ s : ℂ, b < s.re → riemannZeta s ≠ 0

theorem right_of_RH (h : RiemannHypothesis) : RightFree (1/2) := by
  intro s hs hz
  have ht : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [mul_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
  exact hs.ne' (h s hz ht h1)

theorem regularZeta_free {b : ℝ} (hb : 0 ≤ b) (hr : RightFree b)
    {s : ℂ} (hs : b < s.re) : regularZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl|h
  · exact regularZeta_ne_line (by simp)
  rw [regularZeta_eq (ne_zero_of_re_pos (hb.trans_lt hs)) h]
  exact mul_ne_zero (sub_ne_zero.mpr h) (hr s hs)

def fracWeight (x : ℝ) : ℂ :=
  (Ioi (1:ℝ)).indicator (fun t => (t:ℂ) - (⌊t⌋₊:ℂ)) x

theorem fracWeight_meas : Measurable fracWeight := by
  exact Measurable.indicator (by fun_prop : Measurable (fun t : ℝ => (t:ℂ) - (⌊t⌋₊:ℂ)))
    measurableSet_Ioi

theorem fracWeight_le (x : ℝ) : ‖fracWeight x‖ ≤ 1 := by
  by_cases h : x ∈ Ioi (1:ℝ)
  · have hx : 1 < x := h
    rw [fracWeight, indicator_of_mem h, ← ofReal_natCast, ← ofReal_sub, norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith : 0 ≤ x)))]
    linarith [Nat.lt_floor_add_one x]
  · simp [fracWeight, indicator_of_notMem h]

def fracMellin (s : ℂ) := mellin fracWeight (-s)

theorem fracMellin_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fracMellin s := by
  have hd : DifferentiableAt ℂ (mellin fracWeight) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re-1) ?_ ?_ ?_ ?_ ?_
    · refine (locallyIntegrableOn_const (1:ℂ)).mono fracWeight_meas.aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by simpa using fracWeight_le x
    · apply isBigO_of_le
      intro x
      simpa using fracWeight_le x
    · rw [neg_re]; linarith
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
        with x hx
      have hn : x ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt hx)
      simp [fracWeight, indicator_of_notMem hn]
    · linarith
  exact hd.comp s differentiableAt_id.neg

theorem fracMellin_eq (s : ℂ) :
    fracMellin s = ∫ x in Ioi (1:ℝ), fracWeight x * (x:ℂ)^(-(s+1)) := by
  unfold fracMellin mellin
  let g (x : ℝ) := fracWeight x * (x:ℂ)^(-(s+1))
  have he : (fun x : ℝ => (x:ℂ)^(-s-1) • fracWeight x) = (Ioi (1:ℝ)).indicator g := by
    funext x
    by_cases h : x ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h, smul_eq_mul, show -s-1 = -(s+1) by ring, mul_comm]
    · simp [fracWeight, indicator_of_notMem h]
  rw [he, setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
    (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))]

theorem fracMellin_bound {s : ℂ} (hs : 1/2 ≤ s.re) : ‖fracMellin s‖ ≤ 2 := by
  rw [fracMellin_eq]
  have hlt : (-3/2:ℝ) < -1 := by norm_num
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with x hx
    have hx1 : 1 < x := hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), neg_re, add_re, one_re]
    refine (mul_le_of_le_one_left (by positivity) (fracWeight_le x)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  · rw [integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow]
    norm_num

theorem regularZeta_formula_right {s : ℂ} (hs : 1 < s.re) :
    regularZeta s = s - s*(s-1)*fracMellin s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have ho : (fun n => ∑ k ∈ Finset.Icc 1 n, ‖(1:ℕ → ℂ) k‖) =O[atTop]
      fun n => (n:ℝ)^(1:ℝ) := by
    apply isBigO_of_le
    intro n
    simp [Nat.card_Icc]
  have he (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) :
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1:ℕ → ℂ) k) * (x:ℂ)^(-(s+1)) =
      (x:ℂ)^(-s) - fracWeight x * (x:ℂ)^(-(s+1)) := by
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_trans zero_lt_one hx).ne'
    have hx' : (x:ℂ)^(-s) = (x:ℂ) * (x:ℂ)^(-(s+1)) := by
      rw [show -s = 1 + -(s+1) by ring, cpow_add _ _ hn, cpow_one]
    rw [hx', fracWeight, indicator_of_mem hx]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
      Nat.add_sub_cancel]
    ring
  have hlt : (-s).re < -1 := by rw [neg_re]; linarith
  have hlt' : (-(s+1)).re < -1 := by rw [neg_re, add_re, one_re]; linarith
  have hi : IntegrableOn (fun x : ℝ => fracWeight x * (x:ℂ)^(-(s+1))) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hlt' zero_lt_one).bdd_mul fracWeight_meas.aestronglyMeasurable
      (Eventually.of_forall fracWeight_le)
  rw [regularZeta_eq (ne_zero_of_one_lt_re hs) h1, ← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral' _ zero_le_one hs ho, setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub (integrableOn_Ioi_cpow_of_lt hlt zero_lt_one) hi, integral_Ioi_cpow_of_lt hlt
      zero_lt_one, ofReal_one, one_cpow, ← fracMellin_eq, show -s+1 = -(s-1) by ring]
  have hn := sub_ne_zero.mpr h1
  field_simp

theorem regularZeta_formula {s : ℂ} (hs : 0 < s.re) :
    regularZeta s = s - s*(s-1)*fracMellin s := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hm : (2:ℂ) ∈ {z : ℂ | 0 < z.re} := by norm_num
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (f := regularZeta)
    (g := fun z => z - z*(z-1)*fracMellin z) ?_ ?_ (convex_halfSpace_re_gt 0).isPreconnected
    hm ?_ (show s ∈ {z : ℂ | 0 < z.re} from hs)
  · exact DifferentiableOn.analyticOnNhd (fun z hz =>
      (regularZeta_diff (ne_zero_of_re_pos hz)).differentiableWithinAt) ho
  · refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    exact (differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (fracMellin_diff hz))).differentiableWithinAt
  · have ha : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), 1 < z.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    exact ha.mono fun _ hz => regularZeta_formula_right hz

theorem regularZeta_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖regularZeta s‖ ≤ 3 * (1 + ‖s‖)^2 := by
  rw [regularZeta_formula (by linarith : 0 < s.re)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have ht : ‖s-1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s (1:ℂ)
  calc
    _ ≤ ‖s‖ + ‖s‖ * (‖s‖+1) * 2 := by gcongr; exact fracMellin_bound hs
    _ ≤ _ := by nlinarith [norm_nonneg s]

#print axioms right_of_RH
#print axioms regularZeta_formula
#print axioms regularZeta_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius

def dirMajor (a : ℝ) := 1 + ∑' n : ℕ, ‖LSeries.term 1 (a:ℂ) n‖

theorem dirMajor_one (a : ℝ) : 1 ≤ dirMajor a :=
  le_add_of_nonneg_right (tsum_nonneg (fun _ => norm_nonneg _))

theorem dirMajor_pos (a : ℝ) : 0 < dirMajor a := zero_lt_one.trans_le (dirMajor_one a)

theorem bounded_dir_series {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : a ≤ s.re)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖LSeries f s‖ ≤ dirMajor a := by
  have hp : Summable (LSeries.term 1 (a:ℂ)) := LSeriesSummable_one_iff.mpr ha
  have ht (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 (a:ℂ) n‖ := by
    refine (LSeries.norm_term_le s (g := 1) ?_).trans
      (LSeries.norm_term_le_of_re_le_re 1 (show (a:ℂ).re ≤ s.re from hs) n)
    simpa using hf n
  have hh : Summable (LSeries.term f s) := Summable.of_norm_bounded hp.norm ht
  exact (norm_tsum_le_tsum_norm hh.norm).trans <|
    (hh.norm.tsum_le_tsum ht hp.norm).trans (le_add_of_nonneg_left zero_le_one)

theorem zeta_major {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : a ≤ s.re) :
    ‖riemannZeta s‖ ≤ dirMajor a := by
  rw [← LSeries_one_eq_riemannZeta (ha.trans_le hs)]
  exact bounded_dir_series ha hs 1 (by simp)

theorem regularZeta_center {w : ℂ} (hw : w.re = 2) :
    1 ≤ dirMajor 2 * ‖regularZeta w‖ := by
  have hs : 1 < w.re := by linarith
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  have hu : ‖LSeries ↗μ w‖ ≤ dirMajor 2 := by
    apply bounded_dir_series (by norm_num) hw.ge
    intro n
    norm_cast
    exact abs_moebius_le_one
  have h1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have hm : 1 ≤ ‖w-1‖ := by
    have h := re_le_norm (w-1)
    rw [sub_re, one_re, hw] at h
    linarith
  rw [regularZeta_eq (ne_zero_of_one_lt_re hs) h1, norm_mul]
  calc
    1 = ‖LSeries ↗μ w‖ * ‖riemannZeta w‖ := by rw [mul_comm, ← norm_mul, he, norm_one]
    _ ≤ dirMajor 2 * (‖w-1‖ * ‖riemannZeta w‖) :=
      mul_le_mul hu (le_mul_of_one_le_left (norm_nonneg _) hm) (norm_nonneg _) (dirMajor_pos _).le

#print axioms bounded_dir_series
#print axioms regularZeta_center
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Set

theorem disk_inv_bound {R U : ℝ} (hR : 0 < R) (hU : 1 < U)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 R))
    (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ U)
    (hc : 1 ≤ U * ‖f 0‖) {z : ℂ} (hz : ‖z‖ < R)
    (d : ℕ) (hdz : 4 * ‖z‖ ≤ (d:ℝ) * (R - ‖z‖)) :
    ‖(f z)⁻¹‖ ≤ U^(d+1) := by
  have hp : 0 < U := zero_lt_one.trans hU
  have hl := Real.log_pos hU
  have h0 : (0:ℂ) ∈ ball 0 R := mem_ball_self hR
  have hz' : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr hz
  have hnon (w) (hw : w ∈ ball (0:ℂ) R) : 0 < ‖f w‖ := norm_pos_iff.mpr (hn w hw)
  have hh : InnerProductSpace.HarmonicOnNhd (fun w => Real.log ‖f w‖) (ball (0:ℂ) R) :=
    fun w hw => (hd.analyticOnNhd isOpen_ball w hw).harmonicAt_log_norm (hn w hw)
  obtain ⟨F, hF, he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have he' (w) (hw : w ∈ ball (0:ℂ) R) : (F w).re = Real.log ‖f w‖ := he hw
  have hc' := Real.log_nonneg hc
  rw [Real.log_mul hp.ne' (hnon 0 h0).ne'] at hc'
  let g (w : ℂ) := F w - F 0
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    hF.differentiableOn.sub (differentiableOn_const _)
  have hm : MapsTo g (ball (0:ℂ) R) {w : ℂ | w.re ≤ 2 * Real.log U} := by
    intro w hw
    change (F w - F 0).re ≤ _
    rw [sub_re, he' w hw, he' 0 h0]
    linarith [Real.log_le_log (hnon w hw) (hb w hw)]
  have hbc := borelCaratheodory_zero (by positivity) hg hm hR hz' (sub_self _)
  have hbound : ‖g z‖ ≤ (d:ℝ) * Real.log U := by
    refine hbc.trans ((div_le_iff₀ (sub_pos.mpr hz)).mpr ?_)
    calc
      _ = (4 * ‖z‖) * Real.log U := by ring
      _ ≤ ((d:ℝ) * (R - ‖z‖)) * Real.log U := mul_le_mul_of_nonneg_right hdz hl.le
      _ = _ := by ring
  have hr := (abs_le.mp ((abs_re_le_norm (g z)).trans hbound)).1
  unfold g at hr
  rw [sub_re, he' z hz', he' 0 h0] at hr
  rw [norm_inv, ← Real.log_le_log_iff (inv_pos.mpr (hnon z hz')) (by positivity),
    Real.log_inv, Real.log_pow, Nat.cast_succ]
  linarith

def stripBase (t : ℝ) := 1 + |t|

theorem stripBase_one (t : ℝ) : 1 ≤ stripBase t :=
  le_add_of_nonneg_right (abs_nonneg t)

theorem stripBase_pos (t : ℝ) : 0 < stripBase t :=
  zero_lt_one.trans_le (stripBase_one t)

theorem strip_norm {s : ℂ} (h0 : 0 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖s‖ ≤ 2 * stripBase s.im := by
  have h := norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg h0] at h
  unfold stripBase
  linarith [abs_nonneg s.im]

theorem zeta_disk_upper {w u : ℂ} (hw : w.re = 2) (hu : ‖u‖ < 2)
    (hwu : 1/2 ≤ (w+u).re) :
    ‖regularZeta (w+u)‖ ≤ (100 * dirMajor 2) * stripBase w.im ^ 2 := by
  have hw' := strip_norm (s := w) (by linarith) hw.le
  have h0 : 1 + ‖w+u‖ ≤ 5 * stripBase w.im := by
    linarith [stripBase_one w.im, norm_add_le w u]
  calc
    _ ≤ 3 * (1 + ‖w+u‖)^2 := regularZeta_bound hwu
    _ ≤ 3 * (5 * stripBase w.im)^2 := by gcongr
    _ = 75 * stripBase w.im ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [dirMajor_one 2]) (sq_nonneg _)

theorem regularZeta_inv_strip {b σ : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
      ‖(regularZeta s)⁻¹‖ ≤ C * stripBase s.im ^ k := by
  let R := 2 - (σ+b)/2
  have hR : 0 < R := by unfold R; linarith
  have hR' : 2-σ < R := by unfold R; linarith
  have hR2 : R < 2 := by unfold R; linarith
  obtain ⟨d, hd⟩ := exists_nat_gt (8 / (R - (2-σ)))
  have hd' := (div_lt_iff₀ (sub_pos.mpr hR')).mp hd
  have hp := dirMajor_pos 2
  refine ⟨(100 * dirMajor 2)^(d+1), by positivity, 2*(d+1), ?_⟩
  intro s hs hs2
  let w : ℂ := ⟨2, s.im⟩
  let z := s-w
  have hw : w.re = 2 := rfl
  have hwi : w.im = s.im := rfl
  have hze : z = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, w]
  have hz : ‖z‖ ≤ 2-σ := by
    rw [hze, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
    linarith
  have hdz : 4 * ‖z‖ ≤ (d:ℝ) * (R - ‖z‖) := by
    refine le_trans (b := (d:ℝ) * (R - (2-σ))) (by linarith) ?_
    gcongr
  let f := fun u : ℂ => regularZeta (w+u)
  have hlow (u : ℂ) (h : u ∈ ball (0:ℂ) R) : b < (w+u).re := by
    have hn := mem_ball_zero_iff.mp h
    unfold R at hn
    rw [add_re, hw]
    linarith [(abs_le.mp (abs_re_le_norm u)).1]
  have hdif : DifferentiableOn ℂ f (ball 0 R) := by
    intro u h
    have h0 : 0 < (w+u).re := by linarith [hlow u h]
    exact ((regularZeta_diff (ne_zero_of_re_pos h0)).comp u
      (differentiableAt_const w |>.add differentiableAt_id)).differentiableWithinAt
  let U := (100 * dirMajor 2) * stripBase w.im ^ 2
  have hU : 100 * dirMajor 2 ≤ U :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (stripBase_one _))
  have hU' : 1 < U := by linarith [dirMajor_one 2]
  have hc : 1 ≤ U * ‖f 0‖ := by
    unfold f
    rw [add_zero]
    exact (regularZeta_center hw).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have he := disk_inv_bound hR hU' hdif (fun u h => regularZeta_free (by linarith : 0 ≤ b)
    hr (hlow u h)) (fun u h => zeta_disk_upper hw ((mem_ball_zero_iff.mp h).trans hR2)
    (hb.trans (hlow u h).le)) hc (hz.trans_lt hR') d hdz
  unfold f U at he
  rw [show w+z = s by unfold z; ring, hwi, mul_pow, ← pow_mul] at he
  exact he

#print axioms disk_inv_bound
#print axioms regularZeta_inv_strip
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset

def Lright (s : ℂ) := (riemannZeta (2*s) * (s-1)) / regularZeta s

theorem Lright_eq {s : ℂ} (hs : 1 < s.re) : Lright s = Lsum s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [Lright, div_eq_iff (regularZeta_ne_line hs.le), regularZeta_eq (ne_zero_of_one_lt_re hs) h1,
    ← Lsum_mul hs]
  ring

theorem Lright_diff {b : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ Lright s := by
  have hn : 2*s ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [two_mul, add_re, one_re] at hh
    linarith
  have h0 := ne_zero_of_re_pos (by linarith : 0 < s.re)
  exact (((differentiableAt_riemannZeta hn).comp s (differentiableAt_id.const_mul 2)).mul
    (differentiableAt_id.sub_const 1)).div (regularZeta_diff h0)
      (regularZeta_free (by linarith) hr hs)

theorem Lright_growth {b σ : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
      ‖Lright s‖ ≤ C * stripBase s.im ^ k := by
  obtain ⟨C,hC,k,hk⟩ := regularZeta_inv_strip hb hr hl hu
  have hp := dirMajor_pos (2*σ)
  refine ⟨dirMajor (2*σ) * 3 * C, by positivity, k+1, ?_⟩
  intro s h1 h2
  have hz : ‖riemannZeta (2*s)‖ ≤ dirMajor (2*σ) :=
    zeta_major (by linarith) (by rw [two_mul s, add_re]; linarith)
  have hs : ‖s-1‖ ≤ 3 * stripBase s.im := by
    have hn := norm_sub_le s (1:ℂ)
    rw [norm_one] at hn
    linarith [strip_norm (by linarith : 0 ≤ s.re) h2, stripBase_one s.im]
  have ht := stripBase_pos s.im
  rw [Lright, div_eq_mul_inv, norm_mul, norm_mul, pow_succ]
  calc
    _ ≤ dirMajor (2*σ) * (3 * stripBase s.im) * (C * stripBase s.im ^ k) := by
      gcongr
      exact hk s h1 h2
    _ = _ := by ring

def smoothDen (d : ℕ) (s : ℂ) := ∏ j ∈ range (d+1), (s + j)

def smoothK (d : ℕ) (s : ℂ) := (Nat.factorial d : ℂ) / smoothDen d s

def smoothC (d : ℕ) : ℝ := (Nat.factorial d : ℝ) * 3^(d+1)

theorem smoothC_pos (d : ℕ) : 0 < smoothC d :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)

theorem smoothDen_ne (d : ℕ) {s : ℂ} (hs : 0 < s.re) : smoothDen d s ≠ 0 := by
  refine prod_ne_zero_iff.mpr (fun j _ => ne_zero_of_re_pos ?_)
  rw [add_re, natCast_re]
  positivity

theorem smoothK_diff (d : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (smoothK d) s := by
  unfold smoothK
  refine (differentiableAt_const _).div ?_ (smoothDen_ne d hs)
  unfold smoothDen
  fun_prop

theorem smoothDen_bound (d : ℕ) {s : ℂ} (hs : 1/2 ≤ s.re) :
    stripBase s.im ^ (d+1) ≤ 3^(d+1) * ‖smoothDen d s‖ := by
  have h (j : ℕ) : stripBase s.im ≤ 3 * ‖s+j‖ := by
    have h1 := re_le_norm (s+j)
    have h2 := abs_im_le_norm (s+j)
    rw [add_re, natCast_re] at h1
    rw [add_im, natCast_im, add_zero] at h2
    unfold stripBase
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [smoothDen, Complex.norm_prod]
  have he := prod_le_prod (s := range (d+1)) (fun j _ => (stripBase_pos s.im).le) (fun j _ => h j)
  simpa only [prod_mul_distrib, prod_const, card_range] using he

theorem smoothK_bound (d : ℕ) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖smoothK d s‖ * stripBase s.im ^ (d+1) ≤ smoothC d := by
  have h0 : 0 < ‖smoothDen d s‖ :=
    norm_pos_iff.mpr (smoothDen_ne d (by linarith))
  rw [smoothK, norm_div, Complex.norm_natCast, div_mul_eq_mul_div, div_le_iff₀ h0,
      smoothC, mul_assoc]
  exact mul_le_mul_of_nonneg_left (smoothDen_bound d hs) (Nat.cast_nonneg _)

theorem strip_major {k : ℕ} {s : ℂ} (hs : 1/2 ≤ s.re) {f : ℂ} {C : ℝ}
    (h : ‖f‖ ≤ C * stripBase s.im ^ k) :
    ‖smoothK (k+1) s * f‖ ≤ (smoothC (k+1) * C) * (1 + s.im ^ 2)⁻¹ := by
  have hb : 1 + s.im ^ 2 ≤ stripBase s.im ^ 2 := by
    unfold stripBase
    nlinarith [sq_abs s.im, abs_nonneg s.im]
  have hp := stripBase_pos s.im
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg f).trans h) (by positivity)
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖smoothK (k+1) s‖ * (C * stripBase s.im ^ k) * stripBase s.im ^ 2 := by gcongr
    _ = (‖smoothK (k+1) s‖ * stripBase s.im ^ (k+1+1)) * C := by
      rw [show k+1+1 = k+2 by omega, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (smoothK_bound (k+1) hs) hC

#print axioms Lright_growth
#print axioms smoothK_bound
#print axioms strip_major
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Set Filter MeasureTheory Complex
open scoped Topology Interval

def line (a t : ℝ) : ℂ := ↑a + ↑t * I

theorem line_re (a t : ℝ) : (line a t).re = a := by
  simp [line, mul_re]

theorem line_im (a t : ℝ) : (line a t).im = t := by
  simp [line, mul_im]

theorem line_int {f : ℂ → ℂ} {a C : ℝ}
    (hd : ∀ z : ℂ, z.re = a → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C * (1+z.im^2)⁻¹) :
    Integrable (fun t : ℝ => f (line a t)) := by
  have hc : Continuous (fun t : ℝ => f (line a t)) := by
    have hl : Continuous (line a) := by unfold line; fun_prop
    exact continuous_iff_continuousAt.mpr fun t =>
      (hd (line a t) (line_re a t)).continuousAt.comp hl.continuousAt
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa only [line_im] using hb (line a t) (line_re a t)

theorem edge_limit {a b C : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * (1+z.im^2)⁻¹)
    (g : ℝ → ℝ) (hg : ∀ t, (g t)^2 = t^2) :
    Tendsto (fun t => ∫ x in a..b, f (line x (g t))) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => 1+t^2) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact Eventually.of_forall fun t => by
      change t ≤ 1 + t^2
      nlinarith [sq_nonneg (t-1/2)]
  have hc : Tendsto (fun t : ℝ => C * (1+t^2)⁻¹ * |b-a|) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hp).const_mul C).mul_const |b-a|
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun t => ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [uIoc_of_le hab] at hx
  have he := hb (line x (g t)) (by rw [line_re]; exact hx.1.le)
    (by rw [line_re]; exact hx.2)
  rwa [line_im, hg] at he

theorem vertical_shift {a b C : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * (1+z.im^2)⁻¹) :
    (∫ t : ℝ, f (line b t)) = ∫ t : ℝ, f (line a t) := by
  have ha' := line_int (a := a) (f := f) (C := C)
    (fun z h => hd z h.ge (h.le.trans hab)) (fun z h => hb z h.ge (h.le.trans hab))
  have hb' := line_int (a := b) (f := f) (C := C)
    (fun z h => hd z (hab.trans h.ge) h.le) (fun z h => hb z (hab.trans h.ge) h.le)
  have ht := ((edge_limit hab hb (fun t => -t) (fun _ => neg_sq _)).sub
    (edge_limit hab hb (fun t => t) (fun _ => rfl))).add
      ((intervalIntegral_tendsto_integral hb' tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have ht' := (intervalIntegral_tendsto_integral ha' tendsto_neg_atTop_atBot tendsto_id).const_mul I
  rw [sub_zero, zero_add] at ht
  apply mul_left_cancel₀ I_ne_zero
  refine tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun t => ?_)) ht'
  have hh := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-t⟩ ⟨b,t⟩ (by
    intro z hz
    have hzr : z.re ∈ [[a,b]] := hz.1
    rw [uIcc_of_le hab] at hzr
    exact (hd z hzr.1 hzr.2).differentiableWithinAt)
  simp only [smul_eq_mul] at hh
  exact sub_eq_zero.mp hh

#print axioms line_int
#print axioms vertical_shift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Set Complex MeasureTheory Filter
open scoped Topology

def smoothCut (d : ℕ) (x : ℝ) : ℂ := ((max (1-x) 0 : ℝ) : ℂ)^d

theorem cut_cont (d : ℕ) : Continuous (smoothCut d) := by
  unfold smoothCut
  fun_prop

theorem cut_mellin {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (smoothCut d) s (smoothK d s) := by
  let g := fun x : ℝ => (x:ℂ) ^ (s-1) * (1-(x:ℂ))^((d:ℂ)+1-1)
  have hi : IntervalIntegrable g volume 0 1 :=
    betaIntegral_convergent hs (by rw [add_re, natCast_re, one_re]; positivity)
  have he : EqOn (fun x : ℝ => (x:ℂ) ^ (s-1) • smoothCut d x)
      ((Ioc (0:ℝ) 1).indicator g) (Ioi 0) := by
    intro x hx
    change (x:ℂ) ^ (s-1) • smoothCut d x = (Ioc (0:ℝ) 1).indicator g x
    by_cases h : x ≤ 1
    · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx,h⟩), smoothCut,
        max_eq_left (sub_nonneg.mpr h), ofReal_sub, ofReal_one, smul_eq_mul]
      simp only [g, add_sub_cancel_right, cpow_natCast]
    · have hn : x ∉ Ioc (0:ℝ) 1 := fun he => h he.2
      rw [indicator_of_notMem hn, smoothCut, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
        ofReal_zero, zero_pow hd.ne', smul_zero]
  constructor
  · rw [MellinConvergent, integrableOn_congr_fun he measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact betaIntegral_eval_nat_add_one_right hs d

theorem smoothK_int {d : ℕ} (hd : 0 < d) :
    Integrable (fun t : ℝ => smoothK d (line 2 t)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  refine line_int (C := smoothC (k+1) * 1) (fun z h => smoothK_diff _ (by linarith)) ?_
  intro z h
  have he : ‖(1:ℂ)‖ ≤ 1 * stripBase z.im ^ k := by
    rw [norm_one, one_mul]; exact one_le_pow₀ (stripBase_one _)
  simpa only [mul_one] using strip_major (by linarith : 1/2 ≤ z.re) he

theorem smoothCut_inv {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, (x:ℂ) ^ (-line 2 t) * smoothK d (line 2 t)) =
    smoothCut d x := by
  have he (t : ℝ) : mellin (smoothCut d) (line 2 t) = smoothK d (line 2 t) :=
    (cut_mellin hd (by rw [line_re]; norm_num : 0 < (line 2 t).re)).2
  have hv : VerticalIntegrable (mellin (smoothCut d)) 2 := by
    change Integrable (fun t : ℝ => mellin (smoothCut d) (line 2 t))
    simp_rw [he]
    exact smoothK_int hd
  have hr := mellinInv_mellin_eq 2 (smoothCut d) hx
    (cut_mellin hd (s := ((2:ℝ):ℂ)) (by norm_num)).1 hv (cut_cont d).continuousAt
  change (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, (x:ℂ) ^ (-line 2 t) •
    mellin (smoothCut d) (line 2 t)) = _ at hr
  simpa only [smul_eq_mul, he] using hr

#print axioms cut_mellin
#print axioms smoothCut_inv
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Set Filter Complex MeasureTheory ArithmeticFunction

def risTerm (d : ℕ) (N : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (liouville n : ℂ) * (((((n:ℝ)/N:ℝ):ℂ) ^ (-line 2 t)) * smoothK d (line 2 t))

def risIntegrand (d : ℕ) (N : ℝ) (s : ℂ) :=
  (N:ℂ)^s * (smoothK d s * Lright s)

def risSum (d : ℕ) (N : ℝ) : ℂ :=
  ∑' n : ℕ, (liouville n : ℂ) * smoothCut d (n/N)

theorem risTerm_cont (d : ℕ) (N : ℝ) (n : ℕ) : Continuous (risTerm d N n) := by
  have hl : Continuous (line 2) := by unfold line; fun_prop
  have he : Continuous (fun t => smoothK d (line 2 t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (smoothK_diff d (by rw [line_re]; norm_num : 0 < (line 2 t).re)).continuousAt.comp hl.continuousAt
  have hc : Continuous (fun t => ((((n:ℝ)/N:ℝ):ℂ) ^ (-line 2 t))) :=
    hl.neg.const_cpow (.inr fun t => neg_ne_zero.mpr (ne_zero_of_re_pos
      (by rw [line_re]; norm_num : 0 < (line 2 t).re)))
  exact (hc.mul he).const_mul _

theorem risTerm_eq (d : ℕ) {N : ℝ} (hN : 0 < N) (n : ℕ) (t : ℝ) :
    risTerm d N n t =
      ((N:ℂ)^(line 2 t) * smoothK d (line 2 t)) *
        (1/(n:ℂ)^(line 2 t) * (liouville n : ℂ)) := by
  rw [risTerm, ofReal_div, cpow_neg, div_cpow_ofReal_nonneg (Nat.cast_nonneg _) hN.le,
    ofReal_natCast, inv_div, div_eq_mul_inv, one_div]
  ring

theorem line2_term_bound (t : ℝ) (n : ℕ) :
    ‖1/(n:ℂ)^(line 2 t) * (liouville n : ℂ)‖ ≤ 1 / (n:ℝ)^(2:ℝ) := by
  rw [norm_mul, norm_div, norm_one, norm_natCast_cpow_of_re_ne_zero n
    (by rw [line_re]; norm_num : (line 2 t).re ≠ 0), line_re, ← ofReal_intCast,
    norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (liouville_abs _)

theorem risTerm_sum (d : ℕ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    HasSum (fun n => risTerm d N n t) (risIntegrand d N (line 2 t)) := by
  have ht : 1 < (line 2 t).re := by rw [line_re]; norm_num
  have hs : Summable (fun n : ℕ => 1/(n:ℂ)^(line 2 t) * (liouville n : ℂ)) :=
    Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2))
      (line2_term_bound t)
  simp_rw [risTerm_eq d hN]
  rw [risIntegrand, Lright_eq ht, ← mul_assoc]
  exact hs.hasSum.mul_left _

theorem risTerm_bound (d : ℕ) {N : ℝ} (hN : 0 < N) (n : ℕ) (t : ℝ) :
    ‖risTerm d N n t‖ ≤
      (1/(n:ℝ)^(2:ℝ)) * (N^(2:ℝ) * ‖smoothK d (line 2 t)‖) := by
  rw [risTerm_eq d hN, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hN, line_re, mul_comm]
  exact mul_le_mul_of_nonneg_right (line2_term_bound t n) (by positivity)

theorem risTerm_int_sum {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) :
    HasSum (fun n => ∫ t : ℝ, risTerm d N n t) (∫ t : ℝ, risIntegrand d N (line 2 t)) := by
  refine hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) (t : ℝ) => (1/(n:ℝ)^(2:ℝ)) * (N^(2:ℝ) * ‖smoothK d (line 2 t)‖))
    (fun n => (risTerm_cont d N n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (risTerm_bound d hN n)) ?_ ?_ (Eventually.of_forall (risTerm_sum d hN))
  · exact Eventually.of_forall fun t =>
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)).mul_right _
  · simp_rw [tsum_mul_right]
    exact ((smoothK_int hd).norm.const_mul _).const_mul _

theorem risSum_integral {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) :
    risSum d N = (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, risIntegrand d N (line 2 t)) := by
  rw [← (risTerm_int_sum hd hN).tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl|hn
  · simp [risTerm]
  have hx : 0 < (n:ℝ)/N := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hN
  simp only [risTerm, integral_const_mul]
  rw [← smoothCut_inv hd hx]
  simp only [real_smul]
  ring

#print axioms risTerm_int_sum
#print axioms risSum_integral
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Set Complex MeasureTheory

theorem ris_diff {b : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (d : ℕ) {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : b < s.re) :
    DifferentiableAt ℂ (risIntegrand d N) s := by
  have hp : 0 < s.re := by linarith
  exact (differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hN.ne'))).mul
    ((smoothK_diff d hp).mul (Lright_diff hb hr hs))

theorem ris_bound {N : ℝ} (hN : 1 ≤ N) {k : ℕ} {C σ : ℝ} {s : ℂ}
    (hs : 1/2 ≤ s.re) (hu : s.re ≤ σ)
    (h : ‖Lright s‖ ≤ C * stripBase s.im ^ k) :
    ‖risIntegrand (k+1) N s‖ ≤
      (N^σ * (smoothC (k+1) * C)) * (1+s.im^2)⁻¹ := by
  rw [risIntegrand, norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hN), mul_assoc]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN hu) (strip_major hs h)
    (norm_nonneg _) (by positivity)

theorem ris_left_bound {N : ℝ} (hN : 1 ≤ N) {k : ℕ} {C σ : ℝ}
    (hs : 1/2 ≤ σ) (h : ∀ z : ℂ, z.re = σ → ‖Lright z‖ ≤ C * stripBase z.im ^ k) :
    ‖∫ t : ℝ, risIntegrand (k+1) N (line σ t)‖ ≤
      N^σ * (smoothC (k+1) * C) * (∫ t : ℝ, (1+t^2)⁻¹) := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hl := line_re σ t
  simpa only [line_im] using ris_bound hN (hs.trans hl.ge) hl.le (h (line σ t) hl)

theorem smooth_estimate {b σ : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ < 2) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 1 ≤ N →
       ‖risSum d N‖ ≤ A * N^σ := by
  obtain ⟨C,_hC,k,hk⟩ := Lright_growth hb hr hl hu
  let A := ‖(1 / (2 * Real.pi) : ℝ)‖ * (smoothC (k+1) * C) * (∫ t : ℝ, (1+t^2)⁻¹)
  refine ⟨k+1, by omega, |A|+1, by positivity, ?_⟩
  intro N hN
  have hp := zero_lt_one.trans_le hN
  have hv : (∫ t : ℝ, risIntegrand (k+1) N (line 2 t)) =
      (∫ t : ℝ, risIntegrand (k+1) N (line σ t)) := by
    refine vertical_shift (C := N^(2:ℝ) * (smoothC (k+1) * C)) hu.le
      (fun z ha _ => ris_diff hb hr _ hp (hl.trans_le ha)) ?_
    intro z ha hb'
    exact ris_bound hN (by linarith) hb' (hk z ha hb')
  rw [risSum_integral (by omega : 0 < k+1) hp, hv, norm_smul]
  have hi := ris_left_bound (k := k) (C := C) hN (hb.trans hl.le)
    (fun z hz => hk z hz.ge (hz.le.trans hu.le))
  calc
    _ ≤ ‖(1 / (2 * Real.pi) : ℝ)‖ *
        (N^σ * (smoothC (k+1) * C) * (∫ t : ℝ, (1+t^2)⁻¹)) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = A * N^σ := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

#check smooth_estimate
#print axioms ris_left_bound
#print axioms smooth_estimate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset DyadicCheck

theorem rows_rec (a : ℕ → ℝ) (d n : ℕ) :
    rows (d+1) a (n+1) = rows (d+1) a n + rows d a (n+1) := by
  rw [rows_step]
  exact sum_range_succ _ _

theorem rows_kernel (a : ℕ → ℝ) (d n : ℕ) :
    rows (d+1) a n = ∑ i ∈ range (n+1), a i * baseRow d (n-i) := by
  induction d generalizing n with
  | zero => simp [rows, inc, pref, baseRow]
  | succ d ih =>
    induction n with
    | zero =>
      rw [rows_step]
      simp [inc, pref, ih, baseZero]
    | succ n hn =>
      rw [rows_rec, hn, ih, sum_range_succ (n := n+1), sum_range_succ (n := n+1)]
      simp only [Nat.sub_self, baseZero, mul_one, ← add_assoc]
      rw [← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [← mul_add, show n+1-i = n-i+1 by omega, baseRec]

theorem base_factorial_step (d k : ℕ) :
    ((d+1).factorial : ℝ) * baseRow (d+1) k =
      ((d.factorial : ℝ) * baseRow d k) * ((k:ℝ) + d + 1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  linear_combination -(d.factorial:ℝ) * baseRatio d k

theorem base_factorial_bound (d k : ℕ) :
    (k:ℝ)^d ≤ (d.factorial:ℝ) * baseRow d k ∧
    (d.factorial:ℝ) * baseRow d k ≤ ((k:ℝ) + d)^d := by
  induction d with
  | zero => simp [baseRow, rows]
  | succ d ih =>
    rw [base_factorial_step, pow_succ, pow_succ, Nat.cast_succ, ← add_assoc]
    have hp := baseRow_pos d k
    constructor
    · exact mul_le_mul ih.1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
        (Nat.cast_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (ih.2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by positivity)

theorem sum_power_shift (d n : ℕ) :
    ∑ i ∈ range (n+1), ((((n-i:ℕ):ℝ) + d)^d - ((n-i:ℕ):ℝ)^d) ≤
      (d:ℝ) * ((n:ℝ)+1+d)^d := by
  let f (k : ℕ) := (k:ℝ)^d
  have hr := sum_range_reflect (fun k : ℕ => f (k+d) - f k) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  have hs := sum_range_add f d (n+1)
  have ht := sum_range_add f (n+1) d
  have hu : ∑ i ∈ range d, f (n+1+i) ≤ (d:ℝ)*((n:ℝ)+1+d)^d := by
    calc
      _ ≤ ∑ _i ∈ range d, ((n:ℝ)+1+d)^d := by
        apply sum_le_sum
        intro i hi
        unfold f
        rw [Nat.cast_add, Nat.cast_succ]
        gcongr
        exact (mem_range.mp hi).le
      _ = _ := by simp
  have hn : 0 ≤ ∑ i ∈ range d, f i := sum_nonneg fun i _ => by unfold f; positivity
  have h' : ∑ i ∈ range (n+1), (f (n-i+d)-f (n-i)) ≤ (d:ℝ)*((n:ℝ)+1+d)^d := by
    rw [hr, sum_sub_distrib]
    rw [Nat.add_comm d (n+1)] at hs
    simp only [Nat.add_comm d] at hs
    linarith
  simpa only [f, Nat.cast_add] using h'

def powerRow (d n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), liouvilleSeq i * ((n-i:ℕ):ℝ)^d

theorem rows_power_error (d n : ℕ) :
    |(d.factorial : ℝ) * rows (d+1) liouvilleSeq n - powerRow d n| ≤
       (d:ℝ) * ((n:ℝ)+1+d)^d := by
  rw [rows_kernel, powerRow, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_power_shift d n))
  apply sum_le_sum
  intro i _
  have hh := base_factorial_bound d (n-i)
  rw [mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh.1)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hh.1) (liouville_size i)).trans
    (sub_le_sub hh.2 le_rfl)

#print axioms rows_kernel
#print axioms rows_power_error
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset DyadicCheck ArithmeticFunction

theorem cut_step (d n i : ℕ) (hi : i ≤ n) :
    smoothCut d (((i+1:ℕ):ℝ)/((n:ℝ)+1)) * (((n:ℝ)+1:ℝ):ℂ)^d =
      (((n-i:ℕ):ℝ):ℂ)^d := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have ht : ((i+1:ℕ):ℝ)/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul, Nat.cast_succ]
    gcongr
  have he : (1 - ((i+1:ℕ):ℝ)/((n:ℝ)+1)) * ((n:ℝ)+1) = ((n-i:ℕ):ℝ) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne', Nat.cast_sub hi, Nat.cast_succ]
    ring
  rw [smoothCut, max_eq_left (sub_nonneg.mpr ht), ← mul_pow, ← Complex.ofReal_mul, he]

theorem ris_power {d : ℕ} (hd : 0 < d) (n : ℕ) :
    risSum d ((n:ℝ)+1) * (((n:ℝ)+1:ℝ):ℂ)^d = (powerRow d n : ℂ) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have he (i : ℕ) (hi : i ∉ range (n+1+1)) :
      (liouville i:ℂ) * smoothCut d ((i:ℝ)/((n:ℝ)+1)) = 0 := by
    have hn : n+1 ≤ i := by rw [mem_range] at hi; omega
    have ht : 1 ≤ (i:ℝ)/((n:ℝ)+1) := by
      rw [le_div_iff₀ hp, one_mul]
      exact_mod_cast hn
    rw [smoothCut, max_eq_right (sub_nonpos.mpr ht), Complex.ofReal_zero,
      zero_pow hd.ne', mul_zero]
  rw [risSum, tsum_eq_sum he, sum_range_succ', ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, add_zero,
    sum_mul, powerRow, Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, cut_step d n i (by rw [mem_range] at hi; omega), Complex.ofReal_mul,
    Complex.ofReal_pow, ← liouville_succ, Complex.ofReal_intCast]

theorem power_estimate {d : ℕ} (hd : 0 < d) {σ A : ℝ}
    (he : ∀ N : ℝ, 1 ≤ N → ‖risSum d N‖ ≤ A * N^σ) (n : ℕ) :
    |powerRow d n| ≤ A * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← ris_power hd, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_right (he _ (by linarith)) (by positivity)).trans ?_
  exact (show A * ((n:ℝ)+1)^σ * ((n:ℝ)+1)^d =
    A * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ by ring).le

theorem power_error_bound (d n : ℕ) {σ : ℝ} (hs : 0 ≤ σ) :
    (d:ℝ) * ((n:ℝ)+1+d)^d ≤
    ((d:ℝ) * (1+d:ℝ)^d) * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ := by
  have h1 : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2 : (n:ℝ)+1+d ≤ (1+d:ℝ) * ((n:ℝ)+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) d)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hs))
  rw [mul_assoc, ← mul_pow]
  gcongr

theorem fixed_row {b σ : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ < 2) :
    ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |rows (d+1) liouvilleSeq n| ≤
       C * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ := by
  obtain ⟨d,hd,A,hA,he⟩ := smooth_estimate hb hr hl hu
  refine ⟨d, A + (d:ℝ)*(1+d:ℝ)^d, by positivity, ?_⟩
  intro n
  have hf : 1 ≤ (d.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos d)
  calc
    _ ≤ (d.factorial:ℝ) * |rows (d+1) liouvilleSeq n| :=
      le_mul_of_one_le_left (abs_nonneg _) hf
    _ = |(d.factorial:ℝ) * rows (d+1) liouvilleSeq n| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial)]
    _ ≤ |(d.factorial:ℝ) * rows (d+1) liouvilleSeq n - powerRow d n| + |powerRow d n| :=
      by linarith [abs_sub_abs_le_abs_sub ((d.factorial:ℝ) * rows (d+1) liouvilleSeq n) (powerRow d n)]
    _ ≤ _ := by
      have hh := (rows_power_error d n).trans (power_error_bound d n (by linarith : 0 ≤ σ))
      linarith only [hh, power_estimate hd he n]

#print axioms ris_power
#print axioms fixed_row
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Filter
open scoped Topology

theorem base_one_le (i L : ℕ) :
    ((i:ℝ)+1) * baseRow L i ≤ ((L+1:ℕ):ℝ) * baseRow (L+1) i := by
  rw [Nat.cast_succ, ← baseRatio L i]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) L])
    (baseRow_pos L i).le

theorem base_gap (i L n : ℕ) :
    ((i:ℝ)+1)^n * baseRow L i ≤ ((L+n:ℕ):ℝ)^n * baseRow (L+n) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := baseRow_pos (L+n) i
    have hc := baseRow_pos (L+n+1) i
    rw [pow_succ, pow_succ, ← Nat.add_assoc]
    calc
      _ = ((i:ℝ)+1) * (((i:ℝ)+1)^n * baseRow L i) := by ring
      _ ≤ ((i:ℝ)+1) * (((L+n:ℕ):ℝ)^n * baseRow (L+n) i) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((L+n:ℕ):ℝ)^n * (((i:ℝ)+1) * baseRow (L+n) i) := by ring
      _ ≤ ((L+n+1:ℕ):ℝ)^n * (((L+n+1:ℕ):ℝ) * baseRow (L+n+1) i) := by
        refine mul_le_mul ?_ (base_one_le i (L+n)) (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
      _ = _ := by ring

theorem lift_power {σ C : ℝ} (hs : 0 ≤ σ) (hc : 0 < C) {d : ℕ}
    (hf : ∀ n : ℕ, |rows (d+1) liouvilleSeq n| ≤ C * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ)
    (h i : ℕ) (hh : d+1 ≤ h) :
    |rows h liouvilleSeq i| ≤ C * (h:ℝ)^(d+1) * ((i:ℝ)+1)^(σ-1) * baseRow h i := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hh
  let N := (i:ℝ)+1
  let H := ((d+1+L:ℕ):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hH : 0 < H := by unfold H; positivity
  have he (n : ℕ) (hni : n ≤ i) : |rows (d+1) liouvilleSeq n| ≤ C * N^d * N^σ := by
    refine (hf n).trans ?_
    unfold N
    gcongr
  have hg : N^(d+1) * baseRow L i ≤ H^(d+1) * baseRow (d+1+L) i := by
    simpa only [Nat.add_comm L (d+1)] using base_gap i L (d+1)
  refine (bounded_lift liouvilleSeq (d+1) i (C * N^d * N^σ) he L i le_rfl).trans ?_
  have hpow : N^σ = N^(σ-1)*N := by rw [← Real.rpow_add_one hn.ne', sub_add_cancel]
  calc
    _ = (C * N^(σ-1)) * (N^(d+1) * baseRow L i) := by rw [hpow, pow_succ]; ring
    _ ≤ (C * N^(σ-1)) * (H^(d+1) * baseRow (d+1+L) i) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by unfold H N; ring

theorem exp_absorb (d : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, C * (h:ℝ)^d ≤ ((2:ℝ)^h)^δ := by
  have h2 : 1 < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  have ht : Tendsto (fun h : ℕ => C*((h:ℝ)^d / ((2:ℝ)^δ)^h)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d h2).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with h hh
  change C*((h:ℝ)^d / ((2:ℝ)^δ)^h) < 1 at hh
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (h:ℝ) δ,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact hh.le

#print axioms base_gap
#print axioms lift_power
#print axioms exp_absorb
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Filter

def TwoSidedAt (m h : ℕ) : Prop :=
  ∀ N : ℕ, 2^h ≤ N → |(D h N : ℝ)| ≤ ((2:ℝ)^h)^(-alpha m) * (B h N : ℝ)

theorem free_to_twoSided {b : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    {m : ℕ} (hm : 2 ≤ m) (hn : b < nu m) :
    ∀ᶠ h : ℕ in atTop, TwoSidedAt m h := by
  obtain ⟨σ,hl,hu⟩ := exists_between hn
  have hs := (nu_range hm).2
  obtain ⟨d,C,hC,hf⟩ := fixed_row hb hr hl (by linarith : σ < 2)
  have ha := exp_absorb (d+1) C (sub_pos.mpr hu)
  filter_upwards [ha, eventually_ge_atTop (d+1)] with h he hh
  intro N hN
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [D_cast, B_cast]
  have hq : 0 < (2:ℝ)^h := by positivity
  have hN' : (2:ℝ)^h ≤ (i:ℝ)+1 := by exact_mod_cast hN
  have hv : ((i:ℝ)+1)^(σ-1) ≤ ((2:ℝ)^h)^(σ-1) :=
    Real.rpow_le_rpow_of_nonpos hq hN' (by linarith)
  refine (lift_power (by linarith : 0 ≤ σ) hC hf h i hh).trans
    (mul_le_mul_of_nonneg_right ?_ (baseRow_pos _ _).le)
  refine (mul_le_mul he hv (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hq, show nu m - σ + (σ-1) = -alpha m by unfold nu; ring]

theorem WAt_of_twoSided {h m : ℕ} (hm : 2 ≤ m) (ht : TwoSidedAt m h) : WAt m h := by
  rw [WAt_iff hm]
  intro j hj _
  have hN : 2^h ≤ j*2^h := by simpa using Nat.mul_le_mul_right (2^h) hj
  have he := ht (j*2^h) hN
  have hp : 0 < j*2^h := lt_of_lt_of_le (by positivity) hN
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hi, D_cast, B_cast] at he
  rw [hi, Nat.succ_sub_one]
  exact (le_abs_self _).trans he

theorem twoSided_of_RH (hr : RiemannHypothesis) (m : ℕ) (hm : 2 ≤ m) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, TwoSidedAt m h := by
  have he := free_to_twoSided le_rfl (right_of_RH hr) hm (nu_range hm).1
  obtain ⟨H,hH⟩ := eventually_atTop.1 he
  exact ⟨max H 1, le_max_right _ _, fun h hh => hH h ((le_max_left _ _).trans hh)⟩

theorem W_of_RH (hr : RiemannHypothesis) : W := by
  intro m hm
  obtain ⟨H,hH,hh⟩ := twoSided_of_RH hr m hm
  exact ⟨H,hH,fun h he => WAt_of_twoSided hm (hh h he)⟩

theorem W_iff_RH : W ↔ RiemannHypothesis := ⟨RH_of_W, W_of_RH⟩

theorem absolute_iff_RH :
    (∀ m : ℕ, 2 ≤ m → ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, TwoSidedAt m h) ↔ RiemannHypothesis := by
  refine ⟨fun ht => RH_of_W ?_, twoSided_of_RH⟩
  intro m hm
  obtain ⟨H,hH,hh⟩ := ht m hm
  exact ⟨H,hH,fun h he => WAt_of_twoSided hm (hh h he)⟩

#check free_to_twoSided
#check W_of_RH
#check W_iff_RH
#check absolute_iff_RH
#print axioms free_to_twoSided
#print axioms W_of_RH
#print axioms W_iff_RH
#print axioms absolute_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def rise (n : ℕ) (x : ℝ) := Ring.multichoose x n
def poly (n : ℕ) (z : ℂ) := Ring.multichoose z n

theorem step {K : Type*} [Field K] [CharZero K] (n : ℕ) (z : K) :
    Ring.multichoose z (n+1) = ((n:K)+1)⁻¹ * (((n:K)+z) * Ring.multichoose z n) := by
  have h := Ring.choose_add_smul_choose (z+n-1) n 1
  rw [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Nat.cast_one,
    Ring.choose_one_right, sub_add_cancel] at h
  have hne : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Ring.multichoose_eq, Ring.multichoose_eq, Nat.cast_succ,
    show z+((n:K)+1)-1=z+n by ring, add_comm (n:K) z, ← h, inv_mul_cancel_left₀ hne]

theorem rise_step (n : ℕ) (x : ℝ) :
    rise (n+1) x = ((n:ℝ)+1)⁻¹ * (((n:ℝ)+x) * rise n x) := step n x

theorem poly_step (n : ℕ) :
    poly (n+1) = fun z : ℂ => ((n:ℂ)+1)⁻¹ * (((n:ℂ)+z) * poly n z) :=
  funext (step n)

theorem rise_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rise n x := by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise_step]; positivity

theorem poly_real (n : ℕ) (x : ℝ) : poly n x = (rise n x : ℂ) :=
  (Ring.map_multichoose Complex.ofRealHom x n).symm

theorem rise_series {x : ℝ} (a : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n => rise n a * x^n) (1 / (1-x)^a) := by
  have he : x ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx]
    exact ENNReal.ofReal_lt_one.mpr hx'
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add, add_zero, rise, Ring.multichoose_eq] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum he

theorem poly_diff (n : ℕ) : Differentiable ℂ (poly n) := by
  induction n with
  | zero =>
    simp only [show poly 0 = fun _ : ℂ => 1 from funext Ring.multichoose_zero_right]
    exact differentiable_const 1
  | succ n ih => rw [poly_step]; fun_prop

theorem poly_pos {c : ℝ} (hc : 0 < c) (n k : ℕ) :
    0 ≤ iteratedDeriv k (poly n) (c:ℂ) := by
  induction n generalizing k with
  | zero =>
    rw [show poly 0 = fun _ : ℂ => 1 from funext Ring.multichoose_zero_right]
    cases k <;> simp [iteratedDeriv_const]
  | succ n ih =>
    have hc' := zero_le_real.mpr hc.le
    rw [poly_step, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul
      (by fun_prop : ContDiffAt ℂ k (fun z : ℂ => (n:ℂ)+z) (c:ℂ))
      (((poly_diff n).analyticAt _).contDiffAt)]
    refine mul_nonneg ?_ (sum_nonneg fun i _ => ?_)
    · rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_inv]
      exact zero_le_real.mpr (by positivity)
    · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (ih _)
      rcases eq_or_ne i 0 with rfl|hi
      · simpa only [iteratedDeriv_zero] using add_nonneg (Nat.cast_nonneg n) hc'
      · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hi), iteratedDeriv_fun_id]
        simp only [if_neg hi]
        split <;> simp

end NewtonGate

#print axioms NewtonGate.step
#print axioms NewtonGate.rise_series
#print axioms NewtonGate.poly_pos
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def total (a : ℕ → ℝ) (z : ℂ) := ∑' n, (a n:ℂ) * poly n z

def block (a : ℕ → ℝ) (N : ℕ) (z : ℂ) :=
  ∑ n ∈ Finset.range N, (a n:ℂ) * poly n z

theorem block_diff (a : ℕ → ℝ) (N : ℕ) : Differentiable ℂ (block a N) := by
  unfold block
  exact Differentiable.fun_sum (fun i _ => (poly_diff i).const_mul _)

theorem norm_step (n : ℕ) (z : ℂ) :
    ‖poly (n+1) z‖ = ((n:ℝ)+1)⁻¹ * (‖(n:ℂ)+z‖ * ‖poly n z‖) := by
  rw [poly_step, norm_mul, norm_inv, norm_mul,
    show (n:ℂ)+1 = ((n+1:ℝ):ℂ) by simp, norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)]

theorem norm_poly_le {z : ℂ} {t : ℝ} (h : ‖z‖ ≤ t) (n : ℕ) :
    ‖poly n z‖ ≤ rise n t := by
  induction n with
  | zero => simp [poly, rise]
  | succ n ih =>
    rw [norm_step, rise_step]
    have ht : 0 ≤ t := (norm_nonneg _).trans h
    have hu : ‖(n:ℂ)+z‖ ≤ (n:ℝ)+t := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_natCast]
      exact add_le_add le_rfl h
    gcongr

theorem block_mono (a : ℕ → ℝ) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (ha : ∀ n ≥ N, 0 ≤ a n) (k : ℕ) {M : ℕ} (hM : N ≤ M) :
    iteratedDeriv k (block a N) (c:ℂ) ≤ iteratedDeriv k (block a M) (c:ℂ) := by
  let f (i : ℕ) := fun z : ℂ => (a i:ℂ) * poly i z
  have h (i : ℕ) : ContDiffAt ℂ k (f i) (c:ℂ) :=
    (((poly_diff i).const_mul (a i:ℂ)).analyticAt _).contDiffAt
  change iteratedDeriv k (fun z => ∑ i ∈ Finset.range N, f i z) _ ≤
    iteratedDeriv k (fun z => ∑ i ∈ Finset.range M, f i z) _
  rw [iteratedDeriv_fun_sum (fun i _ => h i), iteratedDeriv_fun_sum (fun i _ => h i)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) ?_
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  unfold f
  rw [iteratedDeriv_const_mul_field]
  exact mul_nonneg (zero_le_real.mpr (ha i hi)) (poly_pos hc i k)

theorem block_limit {a : ℕ → ℝ} {t : ℝ}
    (ha : Summable (fun n => a n * rise n t)) :
    TendstoLocallyUniformlyOn (block a) (total a) atTop (ball (0:ℂ) t) := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  refine tendstoUniformlyOn_tsum_nat (f := fun n z => (a n:ℂ) * poly n z) ha.norm ?_
  intro n z hz
  rw [norm_mul, norm_mul, norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mem_ball, dist_zero_right] at hz
  exact (norm_poly_le hz.le n).trans (Real.le_norm_self _)

theorem block_deriv_limit {a : ℕ → ℝ} {t : ℝ}
    (ha : Summable (fun n => a n * rise n t)) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv k (block a N))
        (iteratedDeriv k (total a)) atTop (ball (0:ℂ) t) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using block_limit ha
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    refine ih.deriv (Eventually.of_forall fun N => ?_) isOpen_ball
    intro z _
    have hd (j : ℕ) : AnalyticAt ℂ (iteratedDeriv j (block a N)) z := by
      induction j with
      | zero => simpa only [iteratedDeriv_zero] using (block_diff a N).analyticAt z
      | succ j hj => rw [iteratedDeriv_succ]; exact hj.deriv
    exact (hd k).differentiableAt.differentiableWithinAt

end NewtonGate

#print axioms NewtonGate.block_mono
#print axioms NewtonGate.block_deriv_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem near_real {f g : ℂ → ℂ} {c : ℝ}
    (hf : AnalyticAt ℂ f (c:ℂ)) (hg : AnalyticAt ℂ g (c:ℂ))
    (he : ∀ᶠ x : ℝ in 𝓝 c, f x = g x) :
    f =ᶠ[𝓝 (c:ℂ)] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have hu : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] c) (𝓝[≠] (c:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  intro hn
  obtain ⟨x,hx,h⟩ := ((hu.eventually hn).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact hx h

theorem total_jet {a : ℕ → ℝ} {N : ℕ} (hp : ∀ n ≥ N, 0 ≤ a n)
    {c u : ℝ} (hc : 0 < c) (hu : c < u)
    (hs : Summable (fun n => a n * rise n u)) {G : ℂ → ℂ}
    (hg : AnalyticAt ℂ G (c:ℂ))
    (he : ∀ᶠ x : ℝ in 𝓝 c, total a x = G x) (k : ℕ) :
    iteratedDeriv k (block a N) (c:ℂ) ≤ iteratedDeriv k G (c:ℂ) := by
  have hm : (c:ℂ) ∈ ball (0:ℂ) u := by
    simpa only [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos hc] using hu
  have hd : DifferentiableOn ℂ (total a) (ball (0:ℂ) u) :=
    (block_limit hs).differentiableOn
      (Eventually.of_forall fun j => (block_diff a j).differentiableOn) isOpen_ball
  have he' := near_real (hd.analyticOnNhd isOpen_ball _ hm) hg he
  rw [← he'.iteratedDeriv_eq k]
  exact ge_of_tendsto ((block_deriv_limit hs k).tendsto_at hm)
    (eventually_atTop.2 ⟨N, fun _ h => block_mono a hc hp k h⟩)

theorem compare_real {f g : ℂ → ℂ} {c r t : ℝ}
    (hf : DifferentiableOn ℂ f (ball (c:ℂ) r))
    (hg : DifferentiableOn ℂ g (ball (c:ℂ) r))
    (hp : ∀ k, iteratedDeriv k f (c:ℂ) ≤ iteratedDeriv k g (c:ℂ))
    (ht : c ≤ t) (ht' : t < c+r) :
    f (t:ℂ) ≤ g (t:ℂ) := by
  have hm : (t:ℂ) ∈ ball (c:ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  refine hasSum_le (fun n => ?_) (hasSum_taylorSeries_on_ball hf hm)
    (hasSum_taylorSeries_on_ball hg hm)
  simp only [smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp n)
    (pow_nonneg (sub_nonneg.mpr (real_le_real.mpr ht)) n)) ?_
  rw [← ofReal_natCast, ← ofReal_inv]
  exact zero_le_real.mpr (by positivity)

theorem extend_sum {a : ℕ → ℝ} {N : ℕ} (hp : ∀ n ≥ N, 0 ≤ a n)
    {c u r t : ℝ} (hc : 0 < c) (hu : c < u)
    (hs : Summable (fun n => a n * rise n u)) {G : ℂ → ℂ}
    (hg : DifferentiableOn ℂ G (ball (c:ℂ) r))
    (he : ∀ᶠ x : ℝ in 𝓝 c, total a x = G x)
    (ht : c ≤ t) (ht' : t < c+r) :
    Summable (fun n => a n * rise n t) := by
  have hgc := hg.analyticOnNhd isOpen_ball _ (mem_ball_self (by linarith : 0 < r))
  have hbound (M : ℕ) (hM : N ≤ M) :
      (∑ i ∈ Finset.range M, a i * rise i t) ≤ (G t).re := by
    have hh := compare_real (block_diff a M).differentiableOn hg
      (total_jet (N := M) (fun j hj => hp j (hM.trans hj)) hc hu hs hgc he) ht ht'
    have hreal : block a M t = ((∑ i ∈ Finset.range M, a i * rise i t : ℝ) : ℂ) := by
      simp [block, poly_real]
    rw [hreal] at hh
    exact (Complex.le_def.mp hh).1
  apply (summable_nat_add_iff N).mp
  refine summable_of_sum_range_le (c := (G t).re - ∑ i ∈ Finset.range N, a i * rise i t)
    (fun n => mul_nonneg (hp _ (by omega)) (rise_pos (hc.trans_le ht) _).le) ?_
  intro m
  have hh := hbound (N+m) (by omega)
  rw [Finset.sum_range_add] at hh
  simp only [add_comm N] at hh
  linarith

end NewtonGate

#print axioms NewtonGate.total_jet
#print axioms NewtonGate.compare_real
#print axioms NewtonGate.extend_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem rect_bound {t b R : ℝ} (ht : 0 < t) (hb : b < t) (hR : 0 < R) :
    ∃ C : ℝ, ∀ z : ℂ, z.re < b → ‖z‖ < R →
      ∀ n, ‖poly n z‖ ≤ C * rise n t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R^2 / (t-b))
  let p := fun i => rise i R / rise i t
  let C := ∑ i ∈ Finset.range (N+1), p i
  have hp (i : ℕ) : 0 < p i := div_pos (rise_pos hR i) (rise_pos ht i)
  have hlow (i : ℕ) (hi : i ≤ N) : rise i R ≤ C * rise i t :=
    (div_le_iff₀ (rise_pos ht i)).mp
      (single_le_sum (f := p) (fun j _ => (hp j).le) (mem_range.mpr (by omega)))
  refine ⟨C, ?_⟩
  intro z hz hzr n
  induction n with
  | zero => exact (norm_poly_le hzr.le 0).trans (hlow 0 (Nat.zero_le _))
  | succ n ih =>
    rcases lt_or_ge n N with h|h
    · exact (norm_poly_le hzr.le _).trans (hlow _ h)
    have hs : ‖(n:ℂ)+z‖ ≤ (n:ℝ)+t := by
      have hn : R^2 < (n:ℝ)*(t-b) := (div_lt_iff₀ (sub_pos.mpr hb)).mp
        (hN.trans_le (Nat.cast_le.mpr h))
      have hz' : ‖z‖^2 < R^2 := by gcongr
      have hsq : ‖(n:ℂ)+z‖^2 ≤ ((n:ℝ)+t)^2 := by
        rw [Complex.sq_norm, normSq_apply, add_re, add_im, natCast_re, natCast_im]
        rw [Complex.sq_norm, normSq_apply] at hz'
        nlinarith [mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      nlinarith [norm_nonneg ((n:ℂ)+z), show 0 ≤ (n:ℝ)+t by positivity]
    rw [norm_step, rise_step]
    calc
      _ ≤ ((n:ℝ)+1)⁻¹ * (((n:ℝ)+t) * (C * rise n t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hs ih (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring

theorem total_analytic {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ t : ℝ, 0 < t → t < r → Summable (fun n => a n * rise n t)) :
    AnalyticOnNhd ℂ (total a) {z : ℂ | z.re < r} := by
  intro z hz
  change z.re < r at hz
  obtain ⟨t,ht,ht'⟩ := exists_between (show max z.re 0 < r from max_lt hz hr)
  obtain ⟨hb,hp⟩ := max_lt_iff.mp ht
  obtain ⟨b,hb,hb'⟩ := exists_between hb
  let R := ‖z‖+1
  obtain ⟨C,hC⟩ := rect_bound hp hb' (show 0 < R by unfold R; positivity)
  let U := {w : ℂ | w.re < b} ∩ {w : ℂ | ‖w‖ < R}
  have ho : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : z ∈ U := ⟨hb, lt_add_one ‖z‖⟩
  have hd : DifferentiableOn ℂ (total a) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n w => (a n:ℂ)*poly n w) ((ha t hp ht').norm.mul_left C)
        (fun n => ((poly_diff n).const_mul _).differentiableOn) ho ?_
    intro n w hw
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs (rise n t),
      abs_of_pos (rise_pos hp _), mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hC w hw.1 hw.2 n) (norm_nonneg _)
  exact hd.analyticOnNhd ho z hm

end NewtonGate

#print axioms NewtonGate.rect_bound
#print axioms NewtonGate.total_analytic
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def point (z : ℂ) := 2-2*z
def target (z : ℂ) := (3/4-z) / 2 * regularZeta (point z)
def data (x : ℝ) := -(Real.log (3/4-x) + Real.log (1/2-x) +
    Real.log (riemannZeta ((2-2*x:ℝ):ℂ)).re)
def sheet (z : ℂ) := -(log (3/4-z) + log (point z / 2) +
    log (regularZeta (point z) / point z))

theorem point_re (z : ℂ) : (point z).re = 2-2*z.re := by
  simp [point, mul_re]

theorem target_diff {z : ℂ} (hz : z.re < 3/4) : DifferentiableAt ℂ target z := by
  have hp : point z ≠ 0 := ne_zero_of_re_pos (by rw [point_re]; linarith)
  unfold target
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (3/4-w)/2) z).mul
    ((regularZeta_diff hp).comp z (by unfold point; fun_prop : DifferentiableAt ℂ point z))

theorem sheet_diff {z : ℂ} (hz : ‖z-1/2‖ < 1/4) :
    DifferentiableAt ℂ sheet z := by
  have hpt : ‖point z - 1‖ < 1/2 := by
    rw [show point z - 1 = -2*(z-1/2) by unfold point; ring,
      norm_mul, norm_neg, Complex.norm_ofNat]
    linarith
  have hb : (1:ℝ)/2 < (point z).re := by
    have h : (1-point z).re < 1/2 := (re_le_norm _).trans_lt (by rwa [norm_sub_rev])
    rw [sub_re, one_re] at h
    linarith
  have hp : point z ≠ 0 := ne_zero_of_re_pos (by linarith)
  have ha : 3/4-z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [point_re] at hb
    norm_num [sub_re]
    linarith
  have hd : point z / 2 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp only [div_ofNat_re]
    linarith
  have he : regularZeta (point z) / point z ∈ slitPlane := by
    rw [regularZeta_formula (by linarith : 0 < (point z).re), mul_assoc,
      ← mul_one_sub, mul_div_cancel_left₀ _ hp, sub_eq_add_neg]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_mul]
    nlinarith [fracMellin_bound hb.le, norm_nonneg (point z - 1)]
  have hpd : DifferentiableAt ℂ point z := by unfold point; fun_prop
  have hq : DifferentiableAt ℂ (fun w => regularZeta (point w) / point w) z :=
    ((regularZeta_diff hp).comp z hpd).div hpd hp
  exact ((((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 3/4-w) z).clog ha).add
    ((hpd.div_const 2).clog hd)).add (hq.clog he)).neg

theorem point_real (x : ℝ) : point x = ((2-2*x:ℝ):ℂ) := by simp [point]

theorem regular_real {x : ℝ} (hx : x < 1/2) :
    regularZeta (point x) =
      (((2-2*x-1) * (riemannZeta ((2-2*x:ℝ):ℂ)).re : ℝ) : ℂ) := by
  have hs : 1 < 2-2*x := by linarith
  rw [point_real, regularZeta_eq (ofReal_ne_zero.mpr (by linarith))
    (by exact_mod_cast hs.ne'), ofReal_mul, ofReal_sub (2-2*x) 1, ofReal_one]
  congr 1
  exact eq_re_of_ofReal_le (r := 0) (by simpa using (riemannZeta_pos_of_one_lt hs).le)

theorem sheet_real {x : ℝ} (hx : x < 1/2) :
    sheet x = (data x : ℂ) := by
  have hs : 1 < 2-2*x := by linarith
  have hz := riemannZeta_re_pos_of_one_lt hs
  rw [sheet, regular_real hx, point_real,
    show (3/4:ℂ)-x = ((3/4-x:ℝ):ℂ) by simp,
    show ((2-2*x:ℝ):ℂ)/2 = (((2-2*x)/2:ℝ):ℂ) by simp, ← ofReal_div,
    ← ofReal_log (by linarith : 0 ≤ 3/4-x),
    ← ofReal_log (by linarith : 0 ≤ (2-2*x)/2),
    ← ofReal_log (div_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) hz.le) (by linarith)),
    ← ofReal_add, ← ofReal_add, ← ofReal_neg]
  unfold data
  apply congrArg (fun y : ℝ => ((-y:ℝ):ℂ))
  rw [add_assoc, add_assoc, ← Real.log_mul (by linarith : (2-2*x)/2 ≠ 0)
    (by exact div_ne_zero (mul_ne_zero (by linarith) hz.ne') (by linarith)),
    ← Real.log_mul (by linarith : 1/2-x ≠ 0) hz.ne']
  have h : 2-2*x ≠ 0 := by linarith
  have hq (a b : ℝ) (ha : a ≠ 0) : a/2*(b/a) = b/2 := by field_simp
  rw [hq _ _ h, show 2-2*x-1 = 2*(1/2-x) by ring, mul_assoc, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem target_real {x : ℝ} (hx : x < 1/2) :
    target x * exp (data x : ℂ) = 1 := by
  have hs : 1 < 2-2*x := by linarith
  have hz := riemannZeta_re_pos_of_one_lt hs
  rw [target, regular_real hx, ← ofReal_exp, data, Real.exp_neg, Real.exp_add,
    Real.exp_add, Real.exp_log (by linarith : 0 < 3/4-x),
    Real.exp_log (by linarith : 0 < 1/2-x), Real.exp_log hz]
  have h : ((3/4-x)*(1/2-x)*(riemannZeta ((2-2*x:ℝ):ℂ)).re) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hz.ne'
  have hm : (3/4-(x:ℂ))/2 *
      (((2-2*x-1) * (riemannZeta ((2-2*x:ℝ):ℂ)).re : ℝ) : ℂ) =
      (((3/4-x)*(1/2-x)*(riemannZeta ((2-2*x:ℝ):ℂ)).re : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hm, ofReal_inv, mul_inv_cancel₀ (ofReal_ne_zero.mpr h)]

end NewtonGate

#print axioms NewtonGate.target_diff
#print axioms NewtonGate.sheet_diff
#print axioms NewtonGate.sheet_real
#print axioms NewtonGate.target_real
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def interpolates (a : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1/2 → HasSum (fun n => a n * rise n x) (data x)

theorem total_data {a : ℕ → ℝ} (he : interpolates a) {x : ℝ} (hx : 0 < x)
    (hx' : x < 1/2) : total a x = (data x : ℂ) := by
  have h := Complex.hasSum_ofReal.mpr (he x hx hx')
  simp only [ofReal_mul, ← poly_real] at h
  exact h.tsum_eq

theorem full_sum {a : ℕ → ℝ} (he : interpolates a)
    (hp : ∀ᶠ n in atTop, 0 ≤ a n)
    (t : ℝ) (ht : 0 < t) (ht' : t < 3/4) : Summable (fun n => a n * rise n t) := by
  rcases lt_or_ge t (1/2) with h|h
  · exact (he t ht h).summable
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (t+1/4)/2 < 1/2)
  obtain ⟨u,hu,hu'⟩ := exists_between hc'
  refine extend_sum hN (by linarith : 0 < c) hu (he u (by linarith) hu').summable
    (G := sheet) (r := c-1/4) ?_ ?_ (by linarith) (by linarith)
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply sheet_diff
    have hd : ‖(c:ℂ)-1/2‖ = 1/2-c := by
      rw [show (c:ℂ)-1/2 = ((c-1/2:ℝ):ℂ) by simp, norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith : c-1/2 < 0)]
      ring
    rw [mem_ball, dist_eq_norm] at hz
    refine (norm_sub_le_norm_sub_add_norm_sub z (c:ℂ) (1/2)).trans_lt ?_
    linarith
  · filter_upwards [lt_mem_nhds (by linarith : 0 < c), gt_mem_nhds hc'] with x hx hx'
    rw [total_data he hx hx', sheet_real hx']

theorem identity {a : ℕ → ℝ} (he : interpolates a)
    (hp : ∀ᶠ n in atTop, 0 ≤ a n) {z : ℂ} (hz : z.re < 3/4) :
    target z * Complex.exp (total a z) = 1 := by
  let U := {w : ℂ | w.re < 3/4}
  let f := fun w => target w * Complex.exp (total a w)
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hd : AnalyticOnNhd ℂ target U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw => (target_diff hw).differentiableWithinAt) hU
  have ha : AnalyticOnNhd ℂ (total a) U :=
    total_analytic (by norm_num) (full_sum he hp)
  have hf : AnalyticOnNhd ℂ f U := fun w hw => (hd w hw).mul (ha w hw).cexp
  have hm : ((1/4:ℝ):ℂ) ∈ U := by
    change (((1/4:ℝ):ℂ)).re < 3/4
    norm_num
  refine hf.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 1) analyticOnNhd_const (convex_halfSpace_re_lt _).isPreconnected
    hm (near_real (hf _ hm) analyticAt_const ?_) (show z ∈ U from hz)
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1/4),
    gt_mem_nhds (by norm_num : (1/4:ℝ) < 1/2)] with x hx hx'
  unfold f
  rw [total_data he hx hx', target_real hx']

theorem RH_of_interpolates {a : ℕ → ℝ} (he : interpolates a)
    (hp : ∀ᶠ n in atTop, 0 ≤ a n) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs h0
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
  have hz : (1-s/2).re < 3/4 := by rw [sub_re, one_re, div_ofNat_re]; linarith
  have hh := identity he hp hz
  rw [target, show point (1-s/2) = s by unfold point; ring,
    regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1, h0] at hh
  simp at hh

#check RH_of_interpolates

end NewtonGate

#print axioms NewtonGate.full_sum
#print axioms NewtonGate.identity
#print axioms NewtonGate.RH_of_interpolates
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

def alt (u : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) * ((-1:ℝ)^j * u j)

def values (F : ℝ → ℝ) := alt (fun j : ℕ => F (-(j:ℝ)))

theorem alt_sub (u v : ℕ → ℝ) (n : ℕ) :
    alt (fun j => u j - v j) n = alt u n - alt v n := by
  simp only [alt, mul_sub, sum_sub_distrib]

theorem alt_add (u v : ℕ → ℝ) (n : ℕ) :
    alt (fun j => u j + v j) n = alt u n + alt v n := by
  simp only [alt, mul_add, sum_add_distrib]

theorem alt_mul (c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    alt (fun j => c * u j) n = c * alt u n := by
  rw [alt, alt, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem alt_succ (u : ℕ → ℝ) (n : ℕ) :
    alt u (n+1) = alt (fun j => u j - u (j+1)) n := by
  rw [alt_sub]
  simpa only [alt, pow_succ, mul_one, neg_mul, mul_neg, sum_neg_distrib, sub_eq_add_neg]
    using Finset.sum_choose_succ_mul (fun i _ => (-1:ℝ)^i * u i) n

theorem alt_pow (r : ℝ) (n : ℕ) :
    alt (fun j => r ^ j) n = (1-r)^n := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt_succ, show (fun j : ℕ => r^j - r^(j+1)) = (fun j => (1-r)*r^j) by
      funext j; rw [pow_succ]; ring, alt_mul, ih, pow_succ, mul_comm]

theorem alt_const (r : ℝ) (n : ℕ) :
    alt (fun _ => r) n = r * (0:ℝ)^n := by
  simpa using (alt_mul r (fun j => (1:ℝ)^j) n).trans (congrArg (r * ·) (alt_pow 1 n))

theorem alt_affine (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    alt (fun j => a*(j:ℝ)+b) n = 0 := by
  obtain _|k := n
  · omega
  rw [alt_succ]
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [show (fun j : ℕ => a*(j:ℝ)+b-(a*j+a+b)) = (fun _ => -a) by funext j; ring,
    alt_const, zero_pow (by omega : k ≠ 0), mul_zero]

def term (w r x : ℝ) := w * (r ^ (-x) - 1)

theorem alt_term (w r : ℝ) (n : ℕ) :
    values (term w r) n = w * ((1-r)^n - (0:ℝ)^n) := by
  simp only [values, term, neg_neg, Real.rpow_natCast]
  rw [alt_mul, alt_sub, alt_pow, alt_const, one_mul]

theorem term_series (x w r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    HasSum (fun n => values (term w r) n * rise n x) (term w r x) := by
  have h := ((rise_series x (sub_nonneg.mpr hu) (by linarith : 1-r < 1)).sub
    (rise_series x (le_refl 0) zero_lt_one)).mul_left w
  simp only [sub_sub_cancel, sub_zero, Real.one_rpow, div_one, one_div,
    ← Real.rpow_neg hr.le] at h
  refine h.congr_fun fun n => ?_
  rw [alt_term]
  ring

end NewtonGate

#print axioms NewtonGate.alt_succ
#print axioms NewtonGate.alt_pow
#print axioms NewtonGate.alt_affine
#print axioms NewtonGate.alt_term
#print axioms NewtonGate.term_series
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

variable {β : Type*} [MeasurableSpace β] {μ : Measure β}

theorem integral_values {F : ℝ → ℝ} {f : β → ℝ → ℝ}
    (hi : ∀ x : ℝ, x < 1/2 → Integrable (fun v => f v x) μ)
    (he : ∀ x : ℝ, x < 1/2 → (∫ v, f v x ∂μ) = F x) (n : ℕ) :
    (∫ v, values (f v) n ∂μ) = values F n := by
  have hj (j : ℕ) : -(j:ℝ) < 1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold values alt
  rw [integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul, he _ (hj j)]
  · exact fun j _ => ((hi _ (hj j)).const_mul _).const_mul _

theorem integral_series {F : ℝ → ℝ} (w r : β → ℝ) (hw : Measurable w)
    (hr : Measurable r) (hp : ∀ᵐ v ∂μ, 0 ≤ w v ∧ 0 < r v ∧ r v ≤ 1)
    (hi : ∀ x : ℝ, x < 1/2 → Integrable (fun v => term (w v) (r v) x) μ)
    (he : ∀ x : ℝ, x < 1/2 → (∫ v, term (w v) (r v) x ∂μ) = F x - F 0)
    {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    HasSum (fun n => values F n * rise n x) (F x) := by
  let g := fun v => term (w v) (r v)
  let A := fun (n : ℕ) (v : β) => values (g v) n * rise n x
  have hsum : ∀ᵐ v ∂μ, HasSum (fun n => A n v) (g v x) := by
    filter_upwards [hp] with v hv
    exact term_series x _ _ hv.2.1 hv.2.2
  have hmain : HasSum (fun n => ∫ v, A n v ∂μ) (∫ v, g v x ∂μ) := by
    refine hasSum_integral_of_dominated_convergence A ?_ ?_ ?_ ?_ hsum
    · intro n
      apply Measurable.aestronglyMeasurable
      simp only [A, g, alt_term]
      fun_prop
    · intro n
      filter_upwards [hp] with v hv
      have h : 0 ≤ A n v := by
        simp only [A, g, alt_term]
        exact mul_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr
          (pow_le_pow_left₀ le_rfl (sub_nonneg.mpr hv.2.2) n))) (rise_pos hx n).le
      rw [Real.norm_eq_abs, abs_of_nonneg h]
    · exact hsum.mono fun _ h => h.summable
    · exact (hi x hu).congr (hsum.mono fun _ h => h.tsum_eq.symm)
  have hv := integral_values (F := fun y => F y - F 0) (f := g) hi he
  have h0 := (rise_series x (le_refl 0) zero_lt_one).mul_left (F 0)
  simp only [sub_zero, Real.one_rpow, div_one, mul_one] at h0
  rw [show (∫ v, g v x ∂μ) = F x - F 0 from he x hu] at hmain
  have h := hmain.add h0
  rw [sub_add_cancel] at h
  refine h.congr_fun fun n => ?_
  unfold A
  rw [integral_mul_const, hv, values, values, alt_sub, alt_const]
  ring

end NewtonGate

#print axioms NewtonGate.integral_values
#print axioms NewtonGate.integral_series
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

def lin (a x : ℝ) := - Real.log (a-x)
def ray (a t : ℝ) := t⁻¹ * Real.exp (-(a*t))
def fade (t : ℝ) := Real.exp (-t)

theorem ray_eq (a x t : ℝ) :
    term (ray a t) (fade t) x = t⁻¹ • (fade ((a-x)*t) - fade (a*t)) := by
  unfold ray term fade
  rw [← Real.exp_mul, mul_assoc, mul_sub, ← Real.exp_add, mul_one, smul_eq_mul,
    show -(a*t)+ -t * -x = -((a-x)*t) by ring]

theorem ray_bound {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    IntegrableOn (fun t : ℝ => t⁻¹ • (fade (a*t) - fade (b*t))) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (b-a)
  refine hi.mono' (Measurable.aestronglyMeasurable (by unfold fade; fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have he : Real.exp (-(b*t)) ≤ Real.exp (-(a*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb ht'.le))
  simp only [smul_eq_mul, fade, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr he)), neg_mul]
  apply (inv_mul_le_iff₀ ht').mpr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a-b)*t)) (Real.exp_pos (-(a*t))).le
  rw [← Real.exp_add, show -(a*t)+(a-b)*t = -(b*t) by ring] at h
  linarith

theorem ray_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t⁻¹ • (fade (a*t) - fade (b*t))) (Ioi 0) := by
  rcases le_total a b with h|h
  · exact ray_bound ha h
  · rw [show (fun t : ℝ => t⁻¹ • (fade (a*t) - fade (b*t))) =
        -(fun t : ℝ => t⁻¹ • (fade (b*t) - fade (a*t))) by
          funext t; simp only [Pi.neg_apply, ← smul_neg, neg_sub]]
    exact (ray_bound hb h).neg

theorem lin_series {a x : ℝ} (ha : 1/2 ≤ a) (hx : 0 < x) (hu : x < 1/2) :
    HasSum (fun n => values (lin a) n * rise n x) (lin a x) := by
  have h0 : 0 < a := by linarith
  have hc : Continuous fade := by unfold fade; fun_prop
  refine integral_series (μ := volume.restrict (Ioi 0)) (ray a) fade
    (by unfold ray; fun_prop) hc.measurable ?_ ?_ ?_ hx hu
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold ray fade
    exact ⟨by positivity, Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  · intro y hy
    simp only [ray_eq]
    exact ray_integrable (by linarith : 0 < a-y) h0
  · intro y hy
    simp only [ray_eq]
    have hL : Tendsto fade (𝓝[>] 0) (𝓝 1) := by
      simpa [fade] using (hc.continuousWithinAt :
        ContinuousWithinAt fade (Ioi 0) 0).tendsto
    have h1 : 0 < a-y := by linarith
    rw [Frullani.integral_Ioi_eq (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
      h1 h0 hL Real.tendsto_exp_neg_atTop_nhds_zero (ray_integrable h1 h0),
      smul_eq_mul, Real.log_div h0.ne' h1.ne', lin, lin, sub_zero]
    ring

end NewtonGate

#print axioms NewtonGate.ray_eq
#print axioms NewtonGate.ray_bound
#print axioms NewtonGate.lin_series
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset ArithmeticFunction MeasureTheory
open scoped Topology

namespace NewtonGate

def zlog (x : ℝ) := Real.log (riemannZeta ((2-2*x:ℝ):ℂ)).re

def primePart (x : ℝ) (n : ℕ) :=
  vonMangoldt n / ((n:ℝ)^(2-2*x) * Real.log n)

def primeBase (n : ℕ) := Real.exp (-2 * Real.log n)

theorem primePart_nonneg (x : ℝ) (n : ℕ) : 0 ≤ primePart x n :=
  div_nonneg vonMangoldt_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_natCast_nonneg _))

theorem primePart_integrable {x : ℝ} (hu : x < 1/2) :
    Integrable (primePart x) Measure.count := by
  have h : 1 < 2-2*x := by linarith
  apply integrable_count_iff.mpr
  refine (Summable.of_nonneg_of_le (primePart_nonneg x) ?_
    (Real.summable_one_div_nat_rpow.mpr h)).norm
  intro n
  have hn : vonMangoldt n / Real.log n ≤ 1 := by
    rcases (Real.log_natCast_nonneg n).eq_or_lt with h0|h0
    · simp [← h0]
    · exact (div_le_one h0).mpr vonMangoldt_le_log
  unfold primePart
  rw [mul_comm _ (Real.log _), ← div_div]
  exact div_le_div_of_nonneg_right hn (by positivity)

theorem primePart_sum {x : ℝ} (hu : x < 1/2) :
    (∫ n, primePart x n ∂Measure.count) = zlog x := by
  rw [integral_countable (primePart_integrable hu), zlog,
    log_riemannZeta_eq (by linarith : 1 < 2-2*x)]
  simp [measureReal_def, primePart]

theorem primePart_eq (x : ℝ) (n : ℕ) :
    term (primePart 0 n) (primeBase n) x = primePart x n - primePart 0 n := by
  rw [term, mul_sub, mul_one]
  congr 1
  rcases eq_or_ne n 0 with rfl|hn
  · simp [primePart]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  unfold primePart primeBase
  rw [← Real.exp_mul, Real.rpow_def_of_pos hn', Real.rpow_def_of_pos hn',
    show Real.log n * (2-2*x) = Real.log n * (2-2*0) - (-2 * Real.log n)* -x by ring,
    Real.exp_sub]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem zlog_series {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    HasSum (fun n => values zlog n * rise n x) (zlog x) := by
  refine integral_series (μ := Measure.count) (primePart 0) primeBase
    (measurable_of_countable _) (measurable_of_countable _) ?_ ?_ ?_ hx hu
  · refine Eventually.of_forall fun n => ⟨primePart_nonneg _ _, Real.exp_pos _, ?_⟩
    exact Real.exp_le_one_iff.mpr (by linarith [Real.log_natCast_nonneg n])
  · intro y hy
    simp only [primePart_eq]
    exact (primePart_integrable hy).sub (primePart_integrable (by norm_num))
  · intro y hy
    have h0 : (0:ℝ) < 1/2 := by norm_num
    simp only [primePart_eq]
    rw [integral_sub (primePart_integrable hy) (primePart_integrable h0),
      primePart_sum hy, primePart_sum h0]

theorem data_series : interpolates (values data) := by
  intro x hx hu
  have h := ((lin_series (a := 3/4) (by norm_num) hx hu).add
    (lin_series le_rfl hx hu)).sub (zlog_series hx hu)
  have he : data = fun y => lin (3/4) y + lin (1/2) y - zlog y := by
    funext y
    unfold data lin zlog
    ring
  rw [he]
  refine h.congr_fun fun n => ?_
  unfold values
  rw [alt_sub, alt_add]
  ring

theorem RH_of_sign (hp : ∀ᶠ n in atTop, 0 ≤ values data n) :
    RiemannHypothesis := RH_of_interpolates data_series hp

end NewtonGate

#print axioms NewtonGate.primePart_integrable
#print axioms NewtonGate.primePart_sum
#print axioms NewtonGate.primePart_eq
#print axioms NewtonGate.zlog_series
#print axioms NewtonGate.data_series
#print axioms NewtonGate.RH_of_sign
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology ComplexOrder

namespace NewtonGate

def bern (j : ℕ) : ℚ :=
  (2*(j:ℚ)+1) * (4*(j:ℚ)+3) * |bernoulli (2*(j+1))| / (Nat.factorial (2*(j+1)):ℚ)

def sample (j : ℕ) :=
  (3/4-(-(j:ℝ))) * (1/2-(-(j:ℝ))) *
    (riemannZeta ((2-2*(-(j:ℝ)):ℝ):ℂ)).re

theorem sample_pos (j : ℕ) : 0 < sample j := by
  have hs : 1 < 2 - 2*(-(j:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold sample
  simp only [sub_neg_eq_add]
  exact mul_pos (by positivity) (riemannZeta_re_pos_of_one_lt hs)

theorem even_value (j : ℕ) :
    (riemannZeta ((2-2*(-(j:ℝ)):ℝ):ℂ)).re =
      (2 * Real.pi)^(2*(j+1)) * |(bernoulli (2*(j+1)):ℝ)| /
        (2 * (Nat.factorial (2*(j+1)):ℝ)) := by
  have hs : 1 < 2 - 2*(-(j:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := congrArg Complex.re
    (Complex.eq_coe_norm_of_nonneg (riemannZeta_pos_of_one_lt hs).le)
  rw [Complex.ofReal_re] at h
  rw [h, show ((2-2*(-(j:ℝ)):ℝ):ℂ) = 2*((j+1:ℕ):ℂ) by push_cast; ring,
    riemannZeta_two_mul_nat (Nat.succ_ne_zero j)]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ratCast,
    Complex.norm_natCast]
  have he : (2:ℝ)^(2*(j+1)-1) = 2^(2*(j+1))/2 := by
    apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*(j+1))]
  rw [he, mul_pow]
  simp only [Nat.succ_eq_add_one, div_eq_mul_inv, mul_inv]
  ring

theorem sample_eq (j : ℕ) :
    sample j = (bern j:ℝ) * (2*Real.pi)^(2*(j+1)) / 16 := by
  unfold sample bern
  rw [even_value]
  push_cast
  ring

theorem bern_pos (j : ℕ) : 0 < (bern j:ℝ) := by
  have h := sample_pos j
  rw [sample_eq] at h
  by_contra! hle
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hle (by positivity)) (by positivity))) h

theorem data_bern (j : ℕ) :
    data (-(j:ℝ)) = -(2 * Real.log (2 * Real.pi)) * j +
      (Real.log 16 - 2 * Real.log (2 * Real.pi)) - Real.log (bern j:ℝ) := by
  have hs : 1 < 2 - 2*(-(j:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp : 0 < 3/4-(-(j:ℝ)) := by simp only [sub_neg_eq_add]; positivity
  have hq : 0 < 1/2-(-(j:ℝ)) := by simp only [sub_neg_eq_add]; positivity
  rw [data, ← Real.log_mul hp.ne' hq.ne', ← Real.log_mul (mul_pos hp hq).ne'
    (riemannZeta_re_pos_of_one_lt hs).ne']
  change -Real.log (sample j) = _
  have hr := bern_pos j
  rw [sample_eq, Real.log_div (by positivity) (by norm_num),
    Real.log_mul hr.ne' (by positivity), Real.log_pow]
  push_cast
  ring

end NewtonGate

#print axioms NewtonGate.even_value
#print axioms NewtonGate.sample_eq
#print axioms NewtonGate.bern_pos
#print axioms NewtonGate.data_bern
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

def exponent (n j : ℕ) : ℤ := (-1:ℤ)^j * (n.choose j:ℤ)
def price (n : ℕ) : ℚ := ∏ j ∈ Finset.range (n+1), bern j ^ exponent n j

theorem price_cast (n : ℕ) : (price n:ℝ) =
    ∏ j ∈ Finset.range (n+1), (bern j:ℝ)^exponent n j := by
  simp only [price, Rat.cast_prod, Rat.cast_zpow]

theorem price_pos (n : ℕ) : 0 < (price n:ℝ) := by
  rw [price_cast]
  exact prod_pos fun j _ => zpow_pos (bern_pos j) _

theorem price_log (n : ℕ) :
    Real.log (price n:ℝ) = alt (fun j => Real.log (bern j:ℝ)) n := by
  rw [price_cast, Real.log_prod (fun j _ => (zpow_pos (bern_pos j) _).ne'), alt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_zpow, exponent]
  push_cast
  ring

theorem data_log {n : ℕ} (hn : 2 ≤ n) :
    values data n = -Real.log (price n:ℝ) := by
  unfold values
  simp only [data_bern]
  rw [alt_sub, alt_affine _ _ hn, zero_sub, price_log]

theorem price_iff {n : ℕ} (hn : 2 ≤ n) : price n ≤ 1 ↔ 0 ≤ values data n := by
  rw [data_log hn, neg_nonneg, Real.log_nonpos_iff (price_pos n).le]
  norm_cast

theorem RH_of_product (h : ∀ᶠ n in atTop, price n ≤ 1) : RiemannHypothesis := by
  apply RH_of_sign
  filter_upwards [h, eventually_ge_atTop 2] with n hp hn
  exact (price_iff hn).mp hp

theorem W_of_product (h : ∀ᶠ n in atTop, price n ≤ 1) : W :=
  W_of_RH (RH_of_product h)

#check RH_of_product
#check W_of_product

end NewtonGate

#print axioms NewtonGate.price_cast
#print axioms NewtonGate.price_pos
#print axioms NewtonGate.price_log
#print axioms NewtonGate.data_log
#print axioms NewtonGate.price_iff
#print axioms NewtonGate.RH_of_product
#print axioms NewtonGate.W_of_product
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def guardCoeff (u : ℝ) (n : ℕ) := 1 / (((n:ℝ)+1)*rise n u)

theorem rise_ratio {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (n : ℕ) :
    rise n t / rise n u - rise (n+1) t / rise (n+1) u =
      (u-t) * (rise n t / rise n u) / ((n:ℝ)+u) := by
  have hv := rise_pos ht n
  have hw := rise_pos hu n
  rw [rise_step, rise_step]
  field_simp
  ring

theorem guard_summable {t u : ℝ} (ht : 0 < t) (htu : t < u) (hu : u ≤ 1) :
    Summable (fun n => guardCoeff u n * rise n t) := by
  have hp := ht.trans htu
  have hd := sub_pos.mpr htu
  refine summable_of_sum_range_le (c := 1/(u-t))
    (fun n => ?_) (fun m => ?_)
  · unfold guardCoeff
    have := rise_pos hp n
    have := rise_pos ht n
    positivity
  rw [le_div_iff₀ hd, Finset.sum_mul]
  let R (n : ℕ) := rise n t / rise n u
  calc
    _ ≤ ∑ n ∈ Finset.range m, (R n - R (n+1)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold guardCoeff R
      rw [rise_ratio ht hp]
      have h1 := rise_pos hp n
      have h2 := rise_pos ht n
      calc
        _ = (u-t) * (rise n t / rise n u) / ((n:ℝ)+1) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
        _ ≤ _ := by gcongr
    _ = R 0 - R m := Finset.sum_range_sub' R m
    _ ≤ 1 := by
      have h0 : R 0 = 1 := by simp [R,rise]
      rw [h0]
      exact sub_le_self _ (div_nonneg (rise_pos ht m).le (rise_pos hp m).le)

theorem rise_antitone {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    Antitone (fun n => rise n t) := by
  apply antitone_nat_of_succ_le
  intro n
  change rise (n+1) t ≤ rise n t
  rw [rise_step, inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (by linarith) (rise_pos ht n).le

theorem rise_one (n : ℕ) : rise n 1 = 1 := by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise_step, ih,mul_one, inv_mul_cancel₀ (by positivity)]

theorem rise_vanish {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Tendsto (fun n => rise n t) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans (rise_pos ht n)), ?_⟩
  intro c hc
  obtain ⟨n,hn⟩ : ∃ n, rise n t < c := by
    by_contra! h
    have hs := guard_summable ht hu le_rfl
    apply Real.not_summable_one_div_natCast
    refine (summable_nat_add_iff 1).mp
      (Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hs.div_const c))
    rw [guardCoeff, rise_one, mul_one, le_div_iff₀ hc, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (rise_antitone ht hu.le hm).trans_lt hn

end NewtonGate

#print axioms NewtonGate.rise_ratio
#print axioms NewtonGate.guard_summable
#print axioms NewtonGate.rise_antitone
#print axioms NewtonGate.rise_vanish
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def prefixA (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, a j
def cesaro (a : ℕ → ℝ) (n : ℕ) := prefixA a (n+1) / ((n:ℝ)+1)

theorem cesaro_finite (a : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, cesaro a n * rise n t) * (1-t) =
      (∑ n ∈ Finset.range N, a n * rise n t) - prefixA a N * rise N t := by
  induction N with
  | zero => simp [prefixA]
  | succ n ih =>
    have h : prefixA a (n+1) = prefixA a n + a n := Finset.sum_range_succ a n
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih, cesaro, h, rise_step]
    field_simp
    ring

theorem prefix_limit {a : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hs : Summable (fun n => a n * rise n t)) :
    Tendsto (fun N => prefixA a N * rise N t) atTop (𝓝 0) := by
  let f (N k : ℕ) := if k < N then a k * rise N t else 0
  have hv (k : ℕ) : Tendsto (fun N => f N k) atTop (𝓝 ((fun _ : ℕ => (0:ℝ)) k)) := by
    have h := (rise_vanish ht hu).const_mul (a k)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    simp [f,hN]
  have hb : ∀ᶠ N in atTop, ∀ k, ‖f N k‖ ≤ ‖a k * rise k t‖ := by
    filter_upwards with N
    intro k
    unfold f
    split_ifs with h
    · rw [norm_mul,norm_mul,Real.norm_eq_abs (rise N t), Real.norm_eq_abs (rise k t),
        abs_of_pos (rise_pos ht _), abs_of_pos (rise_pos ht _)]
      exact mul_le_mul_of_nonneg_left (rise_antitone ht hu.le h.le) (norm_nonneg _)
    · rw [norm_zero]
      exact norm_nonneg _
  have hh := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hs.norm hv hb
  rw [tsum_zero] at hh
  refine hh.congr' ?_
  filter_upwards with N
  rw [tsum_eq_sum (s := Finset.range N), prefixA, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
  · exact fun k hk => if_neg (mt Finset.mem_range.mpr hk)

theorem cesaro_norm {a : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hs : Summable (fun n => a n * rise n t)) :
    Summable (fun n => ‖cesaro a n * rise n t‖) := by
  let b := fun n => |a n|
  let C := ∑' n, b n * rise n t
  have hsb : Summable (fun n => b n * rise n t) := by
    refine hs.abs.congr fun n => ?_
    rw [abs_mul,abs_of_pos (rise_pos ht n)]
  refine summable_of_sum_range_le (c := C/(1-t)) (fun n => norm_nonneg _) ?_
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.range N, cesaro b n * rise n t := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (rise_pos ht n)]
      refine mul_le_mul_of_nonneg_right ?_ (rise_pos ht n).le
      rw [cesaro, cesaro, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ C/(1-t) := by
      rw [le_div_iff₀ (sub_pos.mpr hu), cesaro_finite]
      refine (sub_le_self _ (mul_nonneg ?_ (rise_pos ht N).le)).trans ?_
      · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact hsb.sum_le_tsum _ (fun n _ => mul_nonneg (abs_nonneg _) (rise_pos ht n).le)

theorem cesaro_sum {a : ℕ → ℝ} {t c : ℝ} (ht : 0 < t) (hu : t < 1)
    (hs : HasSum (fun n => a n * rise n t) c) :
    HasSum (fun n => cesaro a n * rise n t) (c / (1-t)) := by
  refine (hasSum_iff_tendsto_nat_of_summable_norm (cesaro_norm ht hu hs.summable)).mpr ?_
  have hh := (hs.tendsto_sum_nat.sub (prefix_limit ht hu hs.summable)).div_const (1-t)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards with N
  exact (div_eq_iff (sub_pos.mpr hu).ne').mpr (cesaro_finite a t N).symm

end NewtonGate

#print axioms NewtonGate.cesaro_finite
#print axioms NewtonGate.prefix_limit
#print axioms NewtonGate.cesaro_norm
#print axioms NewtonGate.cesaro_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def smoothed := cesaro (values data)

theorem smoothed_sum {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    HasSum (fun n => smoothed n * rise n x) (data x / (1-x)) :=
  cesaro_sum hx (by linarith) (data_series x hx hu)

theorem total_smoothed {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    total smoothed x = sheet x / (1-x) := by
  have h := Complex.hasSum_ofReal.mpr (smoothed_sum hx hu)
  simp only [ofReal_mul, ← poly_real, ofReal_div, ofReal_sub, ofReal_one] at h
  rw [sheet_real hu]
  exact h.tsum_eq

theorem total_linear (a b : ℕ → ℝ) (d : ℝ) {t : ℝ}
    (ha : Summable (fun n => a n * rise n t))
    (hb : Summable (fun n => b n * rise n t)) :
    total (fun n => d*a n+b n) t = d * total a t + total b t := by
  have h1 := Complex.hasSum_ofReal.mpr ha.hasSum
  have h2 := Complex.hasSum_ofReal.mpr hb.hasSum
  simp only [ofReal_mul, ← poly_real] at h1 h2
  unfold total
  rw [h1.tsum_eq, h2.tsum_eq]
  exact (((h1.mul_left (d:ℂ)).add h2).congr_fun (by
    intro n
    rw [ofReal_add, ofReal_mul, add_mul,mul_assoc])).tsum_eq

theorem sheet_ball {c : ℝ} (hc : c < 1/2) {z : ℂ}
    (hz : z ∈ ball (c:ℂ) (c-1/4)) :
    ‖z-1/2‖ < 1/4 ∧ z.re < 3/4 := by
  have hd : ‖(c:ℂ)-1/2‖ = 1/2-c := by
    rw [show (c:ℂ)-1/2 = ((c-1/2:ℝ):ℂ) by simp, norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : c-1/2 < 0)]
    ring
  rw [mem_ball, dist_eq_norm] at hz
  have hn : ‖z-1/2‖ < 1/4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub z (c:ℂ) (1/2)).trans_lt ?_
    linarith
  have h := (re_le_norm (z-1/2)).trans_lt hn
  rw [sub_re,div_ofNat_re,one_re] at h
  exact ⟨hn,by linarith⟩

theorem extend_reserve {b : ℕ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (hb : ∀ t : ℝ, 0 < t → t < 3/4 → Summable (fun n => b n * rise n t))
    (hp : ∀ᶠ n in atTop, 0 ≤ d*smoothed n + b n)
    (t : ℝ) (ht : 0 < t) (ht' : t < 3/4) :
    Summable (fun n => smoothed n * rise n t) := by
  rcases lt_or_ge t (1/2) with h|h
  · exact (smoothed_sum ht h).summable
  let a := fun n => d*smoothed n + b n
  have ha (x : ℝ) (hx : 0 < x) (hu : x < 1/2) :
      Summable (fun n => a n * rise n x) := by
    refine (((smoothed_sum hx hu).summable.mul_left d).add (hb x hx (by linarith))).congr ?_
    intro n
    simp only [a,add_mul,mul_assoc]
  have hba := total_analytic (by norm_num) hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (t+1/4)/2 < 1/2)
  obtain ⟨u,hu,hu'⟩ := exists_between hc'
  have hs : Summable (fun n => a n * rise n t) := by
    refine extend_sum (a := a) hN (by linarith : 0 < c) hu (ha u (by linarith) hu')
      (G := fun z => (d:ℂ)*(sheet z / (1-z)) + total b z) (r := c-1/4)
      ?_ ?_ (by linarith) (by linarith)
    · intro z hz
      obtain ⟨hz1,hz2⟩ := sheet_ball hc' hz
      have hn : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr (fun h0 => by
        rw [← h0, one_re] at hz2
        norm_num at hz2)
      have hg : DifferentiableAt ℂ (fun w => (d:ℂ)*(sheet w / (1-w))) z := by
        have hd1 := sheet_diff hz1
        fun_prop
      exact (hg.add (hba z hz2).differentiableAt).differentiableWithinAt
    · filter_upwards [lt_mem_nhds (by linarith : 0 < c), gt_mem_nhds hc'] with x hx hx'
      unfold a
      rw [total_linear smoothed b d (smoothed_sum hx hx').summable
        (hb x hx (by linarith)), total_smoothed hx hx']
  refine (summable_mul_left_iff hd).mp ?_
  refine (hs.sub (hb t ht ht')).congr fun n => ?_
  dsimp only [a]
  ring

end NewtonGate

#print axioms NewtonGate.smoothed_sum
#print axioms NewtonGate.total_linear
#print axioms NewtonGate.extend_reserve
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem signed_identity {b : ℕ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (hb : ∀ t : ℝ, 0 < t → t < 3/4 → Summable (fun n => b n * rise n t))
    (hp : ∀ᶠ n in atTop, 0 ≤ d*smoothed n + b n)
    {z : ℂ} (hz : z.re < 3/4) :
    target z * Complex.exp ((1-z) * total smoothed z) = 1 := by
  let U := {w : ℂ | w.re < 3/4}
  let f := fun w => target w * Complex.exp ((1-w) * total smoothed w)
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hg : AnalyticOnNhd ℂ target U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw => (target_diff hw).differentiableWithinAt) hU
  have ha : AnalyticOnNhd ℂ (total smoothed) U :=
    total_analytic (by norm_num) (extend_reserve hd hb hp)
  have hf : AnalyticOnNhd ℂ f U := by
    intro w hw
    exact (hg w hw).mul (((analyticAt_const.sub analyticAt_id).mul (ha w hw)).cexp)
  have hm : ((1/4:ℝ):ℂ) ∈ U := by
    change (((1/4:ℝ):ℂ)).re < 3/4
    norm_num
  refine hf.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 1) analyticOnNhd_const (convex_halfSpace_re_lt _).isPreconnected
    hm (near_real (hf _ hm) analyticAt_const ?_) (show z ∈ U from hz)
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1/4),
    gt_mem_nhds (by norm_num : (1/4:ℝ) < 1/2)] with x hx hx'
  have hn : (1:ℂ)-x ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith
  unfold f
  rw [total_smoothed hx hx',mul_div_cancel₀ _ hn,sheet_real hx',target_real hx']

theorem RH_of_reserve {b : ℕ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (hb : ∀ t : ℝ, 0 < t → t < 3/4 → Summable (fun n => b n * rise n t))
    (hp : ∀ᶠ n in atTop, 0 ≤ d*smoothed n + b n) :
    RiemannHypothesis := by
  apply RH_of_right
  intro s hs h0
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
  have hz : (1-s/2).re < 3/4 := by rw [sub_re, one_re, div_ofNat_re]; linarith
  have hh := signed_identity hd hb hp hz
  rw [target, show point (1-s/2) = s by unfold point; ring,
    regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1, h0] at hh
  simp at hh

theorem RH_of_prefix {C d : ℝ} (hd : d ≠ 0)
    (hp : ∀ᶠ n in atTop, 0 ≤ d*prefixA (values data) (n+1) * rise n (3/4) + C) :
    RiemannHypothesis := by
  apply RH_of_reserve (b := fun n => C * guardCoeff (3/4) n) hd
  · intro t ht hu
    refine ((guard_summable ht hu (by norm_num)).mul_left C).congr fun n => ?_
    exact (mul_assoc _ _ _).symm
  filter_upwards [hp] with n hn
  have h1 := rise_pos (by norm_num : (0:ℝ) < 3/4) n
  have h2 : 0 < ((n:ℝ)+1)*rise n (3/4) := by positivity
  refine (div_nonneg hn h2.le).trans_eq ?_
  unfold smoothed cesaro guardCoeff
  rw [add_div, mul_div_mul_right _ _ h1.ne']
  ring

end NewtonGate

#print axioms NewtonGate.signed_identity
#print axioms NewtonGate.RH_of_reserve
#print axioms NewtonGate.RH_of_prefix
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def cumPrice (n : ℕ) : ℚ := ∏ j ∈ Finset.range (n+1), price j
def initial : ℝ := prefixA (values data) 2 + Real.log (cumPrice 1:ℝ)

theorem cumPrice_pos (n : ℕ) : 0 < (cumPrice n:ℝ) := by
  rw [cumPrice,Rat.cast_prod]
  exact Finset.prod_pos fun j _ => price_pos j

theorem cumPrice_step (n : ℕ) : cumPrice (n+1) = cumPrice n * price (n+1) :=
  Finset.prod_range_succ _ _

theorem cumPrice_eq {n : ℕ} (hn : 1 ≤ n) :
    prefixA (values data) (n+1) + Real.log (cumPrice n:ℝ) = initial := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [cumPrice_step, Rat.cast_mul, Real.log_mul (cumPrice_pos n).ne' (price_pos _).ne',
      prefixA, Finset.sum_range_succ _ (n+1),data_log (by omega : 2 ≤ n+1)]
    unfold prefixA at ih
    linarith

theorem cumulative_limit {t : ℝ} (ht : 0 < t) (hu : t < 1/2) :
    Tendsto (fun n => Real.log (cumPrice n:ℝ) * rise n t) atTop (𝓝 0) := by
  have hs := (data_series t ht hu).summable
  have h := ((rise_vanish ht (by linarith)).const_mul initial).sub
    ((prefix_limit ht (by linarith) hs).add hs.tendsto_atTop_zero)
  rw [mul_zero,zero_add,zero_sub,neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := cumPrice_eq hn
  rw [prefixA,Finset.sum_range_succ] at he
  change initial * rise n t - (prefixA (values data) n * rise n t +
    values data n * rise n t) = Real.log (cumPrice n:ℝ)*rise n t
  rw [← add_mul,← sub_mul,prefixA]
  congr 1
  linarith

theorem RH_of_cumulative {d C : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ n in atTop, d*Real.log (cumPrice n:ℝ) * rise n (3/4) ≤ C) :
    RiemannHypothesis := by
  apply RH_of_prefix (C := C + |d*initial|) hd
  filter_upwards [h, eventually_ge_atTop 1] with n hN hn
  have he := cumPrice_eq hn
  have hb : rise n (3/4) ≤ 1 := by
    have h1 := rise_antitone (t := 3/4) (by norm_num) (by norm_num) (Nat.zero_le n)
    simpa [rise] using h1
  have hp := rise_pos (by norm_num : (0:ℝ) < 3/4) n
  have hl : -(d*initial)*rise n (3/4) ≤ |d*initial| :=
    (mul_le_mul_of_nonneg_right (neg_le_abs _) hp.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) hb)
  rw [show prefixA (values data) (n+1) = initial - Real.log (cumPrice n:ℝ) from by linarith]
  linarith

theorem W_of_cumulative {d C : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ n in atTop, d*Real.log (cumPrice n:ℝ) * rise n (3/4) ≤ C) : W :=
  W_of_RH (RH_of_cumulative hd h)

#check cumulative_limit
#check RH_of_cumulative
#check W_of_cumulative

end NewtonGate

#print axioms NewtonGate.cumPrice_pos
#print axioms NewtonGate.cumPrice_eq
#print axioms NewtonGate.cumulative_limit
#print axioms NewtonGate.RH_of_cumulative
#print axioms NewtonGate.W_of_cumulative
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset ArithmeticFunction MeasureTheory
open scoped Topology

namespace NewtonGate

theorem kernel_decay {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (k : ℕ) :
    (1+((k:ℝ)+1)*q)^2 * (1-q)^k ≤ 4 := by
  have h : 1+((k:ℝ)+1)*q ≤ 2*Real.exp (k*q/2) := by
    linarith [Real.add_one_le_exp (k*q/2)]
  have h1 : 1-q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  calc
    _ ≤ (2*Real.exp (k*q/2))^2 * Real.exp (-q)^k := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) h _)
        (pow_le_pow_left₀ (sub_nonneg.mpr hu) h1 _) (pow_nonneg (sub_nonneg.mpr hu) _)
        (by positivity)
    _ = 4 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc,
        ← Real.exp_add, show ((2:ℕ):ℝ)*(k*q/2)+k*(-q) = 0 by push_cast; ring,
        Real.exp_zero]
      norm_num

theorem kernel_first {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1+(n:ℝ)*q) * (1-q)^n ≤ 4 := by
  obtain _|k := n
  · omega
  rw [Nat.cast_succ,pow_succ]
  refine le_trans ?_ (kernel_decay hq hu k)
  have h1 : 1-q ≤ 1+((k:ℝ)+1)*q := by nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
  rw [sq]
  calc
    _ = (1+((k:ℝ)+1)*q)*(1-q)*(1-q)^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (pow_nonneg (sub_nonneg.mpr hu) _)

theorem sqrt_fraction (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) :
    1/(x^2+y^2) ≤ 4/(x+y) - 4/(x+1+y) := by
  have hp : 0 < y := by linarith
  have h1 : 0 < x+y := by positivity
  have h2 : 0 < x+1+y := by positivity
  have h3 : 0 < x^2+y^2 := by positivity
  field_simp
  nlinarith [sq_nonneg (x-y), mul_le_mul_of_nonneg_left (by linarith : 1 ≤ x+y) h1.le]

end NewtonGate

#print axioms NewtonGate.kernel_decay
#print axioms NewtonGate.kernel_first
#print axioms NewtonGate.sqrt_fraction
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset ArithmeticFunction MeasureTheory
open scoped Topology

namespace NewtonGate

theorem decreasing_sum (w f g : ℕ → ℝ) (hw : Antitone w)
    (hp : ∀ n, 0 ≤ w n) (hs : ∀ n, ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range n, g i)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, w i * f i ≤ ∑ i ∈ Finset.range n, w i * g i := by
  have h1 := Finset.sum_range_by_parts w f n
  have h2 := Finset.sum_range_by_parts w g n
  simp only [smul_eq_mul] at h1 h2
  rw [h1,h2]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (hs _) (hp _))
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonpos_left (hs _) (sub_nonpos.mpr (hw (Nat.le_succ i)))

theorem mass_psi (M : ℕ) :
    ∑ m ∈ Finset.range M, vonMangoldt m ≤ 7*(M:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) M)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)))
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_range.mp hi).le⟩)
      (fun _ _ _ => vonMangoldt_nonneg)
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem weighted_sum (y : ℝ) (hy : 1 ≤ y) (M : ℕ) :
    ∑ m ∈ Finset.range M, (1/((m:ℝ)^2+y^2))*(2*vonMangoldt m+1) ≤ 60/y := by
  have hy' : 0 < y := by linarith
  let w (m : ℕ) := 1/((m:ℝ)^2+y^2)
  have hw : Antitone w := by
    intro i j hij
    unfold w
    gcongr
  have hs (N : ℕ) :
      ∑ m ∈ Finset.range N, (2*vonMangoldt m+1) ≤ ∑ _m ∈ Finset.range N, (15:ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linarith [mass_psi N]
  refine (decreasing_sum w _ _ hw (fun _ => by unfold w; positivity) hs M).trans ?_
  rw [← Finset.sum_mul]
  let R (m : ℕ) := 4/((m:ℝ)+y)
  calc
    _ ≤ (∑ m ∈ Finset.range M, (R m - R (m+1)))*15 := by
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      unfold R w
      rw [Nat.cast_succ]
      exact sqrt_fraction m y (Nat.cast_nonneg _) hy
    _ = (R 0 - R M)*15 := by rw [Finset.sum_range_sub']
    _ ≤ R 0 * 15 := by
      have : 0 ≤ R M := by unfold R; positivity
      gcongr
      exact sub_le_self _ this
    _ = 60/y := by simp only [R,Nat.cast_zero,zero_add]; ring

end NewtonGate

#print axioms NewtonGate.decreasing_sum
#print axioms NewtonGate.mass_psi
#print axioms NewtonGate.weighted_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset ArithmeticFunction MeasureTheory
open scoped Topology

namespace NewtonGate

def primeAtom (n m : ℕ) := primePart 0 m * (1-primeBase m)^n

theorem primeBase_le (m : ℕ) : primeBase m ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [Real.log_natCast_nonneg m])

theorem primeAtom_nonneg (n m : ℕ) : 0 ≤ primeAtom n m :=
  mul_nonneg (primePart_nonneg _ _) (pow_nonneg (sub_nonneg.mpr (primeBase_le _)) _)

theorem zlog_atom {n : ℕ} (hn : 1 ≤ n) :
    values zlog n = ∑' m, primeAtom n m := by
  have hv := integral_values (μ := Measure.count) (F := zlog)
    (f := fun m x => primePart x m)
    (fun _ h => primePart_integrable h) (fun _ h => primePart_sum h) n
  have h1 (m : ℕ) : values (fun x => primePart x m) n = primeAtom n m := by
    have hh := alt_term (primePart 0 m) (primeBase m) n
    simp only [values,primePart_eq,alt_sub,alt_const,zero_pow (by omega : n ≠ 0),
      mul_zero,sub_zero] at hh
    exact hh
  simp only [h1] at hv
  rw [← hv]
  have hi : Integrable (primeAtom n) Measure.count := by
    apply (primePart_integrable (x := 0) (by norm_num)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with m
    rw [Real.norm_eq_abs,abs_of_nonneg (primeAtom_nonneg n m)]
    exact mul_le_of_le_one_right (primePart_nonneg _ _)
      (pow_le_one₀ (sub_nonneg.mpr (primeBase_le m))
        (sub_le_self _ (Real.exp_pos _).le))
  rw [integral_countable hi]
  simp [measureReal_def]

theorem primeBase_eq {m : ℕ} (hm : 0 < (m:ℝ)) : primeBase m = 1/(m:ℝ)^2 := by
  rw [primeBase,neg_mul,Real.exp_neg, show (2:ℝ)*Real.log m =
    Real.log ((m:ℝ)^2) by rw [Real.log_pow];norm_num,Real.exp_log (by positivity), one_div]

theorem log_weight (n m : ℕ) (hn : 1 ≤ n) :
    Real.log n * (vonMangoldt m / Real.log m) ≤
      2*vonMangoldt m + n*primeBase m := by
  have hp : 0 ≤ primeBase m := (Real.exp_pos _).le
  rcases (Real.log_natCast_nonneg m).eq_or_lt with h|h
  · rw [← h,div_zero,mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) vonMangoldt_nonneg) (by positivity)
  have hm : 0 < (m:ℝ) := by
    have hm0 : m ≠ 0 := fun h0 => by simp [h0] at h
    exact_mod_cast Nat.pos_of_ne_zero hm0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp' : 0 < primeBase m := Real.exp_pos _
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)*primeBase m)
  rw [Real.log_mul hn'.ne' hp'.ne', primeBase, Real.log_exp] at ht
  have hl : Real.log n ≤ 2*Real.log m + n*primeBase m := by
    unfold primeBase
    linarith
  have hq := div_nonneg (vonMangoldt_nonneg (n := m)) h.le
  refine (mul_le_mul_of_nonneg_right hl hq).trans ?_
  rw [add_mul,mul_assoc (2:ℝ), mul_div_cancel₀ _ h.ne']
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    ((div_le_one h).mpr vonMangoldt_le_log))

end NewtonGate

#print axioms NewtonGate.zlog_atom
#print axioms NewtonGate.primeBase_eq
#print axioms NewtonGate.log_weight
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset ArithmeticFunction MeasureTheory
open scoped Topology

namespace NewtonGate

theorem kernel_both {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1+(n:ℝ)*q)^2 * (1-q)^n ≤ 4 := by
  obtain _|k := n
  · omega
  rw [Nat.cast_succ,pow_succ (1-q) k,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _)
    (pow_nonneg (sub_nonneg.mpr hu) k)) (sub_le_self _ hq)).trans
      (kernel_decay hq hu k)

theorem primeAtom_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.log n * primeAtom n m ≤ 4 * (1/((m:ℝ)^2+n) * (2*vonMangoldt m+1)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv : 0 ≤ vonMangoldt m := vonMangoldt_nonneg
  rcases eq_or_ne m 0 with rfl|hm
  · simp only [primeAtom,primePart,Nat.cast_zero,Real.log_zero,mul_zero,div_zero,
      zero_mul]
    positivity
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hq : 0 ≤ primeBase m := (Real.exp_pos _).le
  have hr : 0 ≤ 1-primeBase m := sub_nonneg.mpr (primeBase_le m)
  have h : primePart 0 m =
      (vonMangoldt m / Real.log m) * primeBase m := by
    rw [primePart, primeBase_eq hm', mul_zero, sub_zero, Real.rpow_two,
      mul_comm ((m:ℝ)^2), ← div_div, div_eq_mul_one_div]
  have he : primeBase m * ((m:ℝ)^2+n) = 1+n*primeBase m := by
    rw [mul_add,primeBase_eq hm',one_div,inv_mul_cancel₀ (by positivity),mul_comm (n:ℝ)]
  have h1 : Real.log n * (vonMangoldt m / Real.log m) ≤
      (2*vonMangoldt m + 1)*(1+n*primeBase m) := by
    refine (log_weight n m hn).trans ?_
    nlinarith [mul_nonneg hv (by positivity : 0 ≤ (n:ℝ)*primeBase m)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (m:ℝ)^2+n)).mp
  calc
    _ = (Real.log n * (vonMangoldt m / Real.log m)) *
          ((1+n*primeBase m)*(1-primeBase m)^n) := by
      rw [primeAtom,h,← he]
      ring
    _ ≤ ((2*vonMangoldt m+1)*(1+n*primeBase m)) *
          ((1+n*primeBase m)*(1-primeBase m)^n) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2*vonMangoldt m+1)*((1+n*primeBase m)^2*(1-primeBase m)^n) := by ring
    _ ≤ (2*vonMangoldt m+1)*4 :=
      mul_le_mul_of_nonneg_left (kernel_both hq (primeBase_le m) hn) (by positivity)
    _ = _ := by
      have hd : 0 < (m:ℝ)^2+n := by positivity
      field_simp

theorem zlog_bound {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ values zlog n ∧ Real.log n * values zlog n ≤ 240/Real.sqrt n := by
  rw [zlog_atom hn]
  refine ⟨tsum_nonneg (primeAtom_nonneg n), ?_⟩
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le (fun m => mul_nonneg (Real.log_natCast_nonneg _)
    (primeAtom_nonneg _ _)) ?_
  intro M
  refine (Finset.sum_le_sum (s := Finset.range M) (fun m _ => primeAtom_le hn m)).trans ?_
  rw [← Finset.mul_sum]
  have hy : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h := weighted_sum (Real.sqrt n) hy M
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end NewtonGate

#print axioms NewtonGate.kernel_both
#print axioms NewtonGate.primeAtom_le
#print axioms NewtonGate.zlog_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

def halfExp (t : ℝ) := Real.exp (-(t/2))

def curve (n : ℕ) (t : ℝ) := -16*halfExp t/(1+Real.sqrt n * halfExp t)
def slope (n : ℕ) (t : ℝ) := 8*halfExp t/(1+Real.sqrt n * halfExp t)^2

theorem curve_deriv (n : ℕ) (t : ℝ) : HasDerivAt (curve n) (slope n t) t := by
  have hp : 0 < halfExp t := Real.exp_pos _
  have h : HasDerivAt halfExp (halfExp t * (-(1/2))) t :=
    ((hasDerivAt_id' t).div_const (2:ℝ)).neg.exp
  have h1 := (h.const_mul (-16:ℝ)).fun_div
    ((h.const_mul (Real.sqrt n)).const_add (1:ℝ))
    (show 1+Real.sqrt n * halfExp t ≠ 0 by positivity)
  refine h1.congr_deriv ?_
  unfold slope
  ring

theorem curve_lim (n : ℕ) : Tendsto (curve n) atTop (𝓝 0) := by
  have h : Tendsto halfExp atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((show Tendsto (fun y : ℝ => y) atTop atTop from tendsto_id).atTop_div_const (by norm_num : (0:ℝ)<2))
  have hl := (h.const_mul (-16:ℝ)).div ((h.const_mul (Real.sqrt n)).const_add (1:ℝ))
    (by norm_num)
  simp only [mul_zero,add_zero,zero_div] at hl
  exact hl

theorem slope_nonneg (n : ℕ) (t : ℝ) : 0 ≤ slope n t := by
  unfold slope halfExp
  positivity

theorem slope_bound {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (slope n) (Ioi 0) ∧
       (∫ t in Ioi (0:ℝ), slope n t) ≤ 16 / Real.sqrt n := by
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt (curve n) (slope n t) t := fun t _ => curve_deriv n t
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ slope n t := fun t _ => slope_nonneg n t
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (curve_lim n), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (curve_lim n)]
  simp only [curve, halfExp, zero_div, neg_zero, Real.exp_zero, mul_one, zero_sub,
    neg_div, neg_neg]
  have h : 0 < Real.sqrt n := Real.sqrt_pos_of_pos (by exact_mod_cast (by omega : 0 < n))
  exact div_le_div_of_nonneg_left (by norm_num) h (by linarith)

end NewtonGate

#print axioms NewtonGate.curve_deriv
#print axioms NewtonGate.curve_lim
#print axioms NewtonGate.slope_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

theorem log_ray_factor {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.log n * t⁻¹ * (1-fade t) ≤ 1+n*fade t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < fade t := Real.exp_pos _
  have hs : 0 ≤ 1-fade t := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  have hr : 1-fade t ≤ t := by unfold fade; linarith [Real.add_one_le_exp (-t)]
  have hl : Real.log n ≤ t+n*fade t := by
    have h := Real.log_le_sub_one_of_pos (mul_pos hn' hq)
    rw [Real.log_mul hn'.ne' hq.ne', show Real.log (fade t) = -t from Real.log_exp _] at h
    linarith
  rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_right hl hs
  have h2 := mul_le_mul_of_nonneg_left hr (mul_pos hn' hq).le
  nlinarith [mul_pos ht hq]

theorem log_ray_decay {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.log n * t⁻¹ * (1-fade t)^n ≤ 4/(1+n*fade t) := by
  have hq : 0 < fade t := Real.exp_pos _
  have hu : fade t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have h := log_ray_factor hn ht
  obtain _|k := n
  · omega
  rw [pow_succ',← mul_assoc,le_div_iff₀ (by positivity : 0 < 1 + (↑(k+1:ℕ):ℝ)*fade t)]
  calc
    _ ≤ (1+ (↑(k+1:ℕ):ℝ)*fade t)*(1-fade t)^k*(1+(↑(k+1:ℕ):ℝ)*fade t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (pow_nonneg (sub_nonneg.mpr hu) k)) (by positivity)
    _ = (1+((k:ℝ)+1)*fade t)^2*(1-fade t)^k := by push_cast; ring
    _ ≤ 4 := kernel_decay hq.le hu k

theorem ray_to_slope {a t : ℝ} (ha : 1/2 ≤ a) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Real.log n * (ray a t * (1-fade t)^n) ≤ slope n t := by
  have hp : 0 < halfExp t := Real.exp_pos _
  have hq : 0 < fade t := Real.exp_pos _
  have h1 : Real.exp (-(a*t)) ≤ halfExp t :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : (1+Real.sqrt n*halfExp t)^2 ≤ 2*(1+n*fade t) := by
    have hsq : (Real.sqrt n*halfExp t)^2 = n*fade t := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),halfExp,← Real.exp_nat_mul,
        show ((2:ℕ):ℝ)* -(t/2) = -t by push_cast;ring]
      rfl
    nlinarith [sq_nonneg (1-Real.sqrt n*halfExp t)]
  calc
    _ = (Real.log n * t⁻¹ * (1-fade t)^n)*Real.exp (-(a*t)) := by unfold ray; ring
    _ ≤ 4/(1+n*fade t)*halfExp t := mul_le_mul (log_ray_decay hn ht) h1
      (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      unfold slope
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h2 hp.le]

end NewtonGate

#print axioms NewtonGate.log_ray_factor
#print axioms NewtonGate.log_ray_decay
#print axioms NewtonGate.ray_to_slope
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset MeasureTheory
open scoped Topology

namespace NewtonGate

theorem lin_atom {a : ℝ} (ha : 1/2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    values (lin a) n = ∫ t in Ioi (0:ℝ), ray a t * (1-fade t)^n := by
  have hi (x : ℝ) (hx : x < 1/2) :
      IntegrableOn (fun t : ℝ => term (ray a t) (fade t) x) (Ioi 0) := by
    simp only [ray_eq]
    exact ray_integrable (by linarith : 0 < a-x) (by linarith)
  have he (x : ℝ) (hx : x < 1/2) :
      (∫ t in Ioi (0:ℝ), term (ray a t) (fade t) x) = lin a x - lin a 0 := by
    have h0 : 0 < a := by linarith
    have hc : Continuous fade := by unfold fade; fun_prop
    have hl : Tendsto fade (𝓝[>] 0) (𝓝 1) := by
      simpa [fade] using (hc.continuousWithinAt :
        ContinuousWithinAt fade (Ioi 0) 0).tendsto
    have h1 : 0 < a-x := by linarith
    simp only [ray_eq]
    rw [Frullani.integral_Ioi_eq (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
      h1 h0 hl Real.tendsto_exp_neg_atTop_nhds_zero (ray_integrable h1 h0),
      smul_eq_mul, Real.log_div h0.ne' h1.ne', lin, lin, sub_zero]
    ring
  have hv := integral_values (μ := volume.restrict (Ioi 0))
    (f := fun t => term (ray a t) (fade t)) (F := fun x => lin a x - lin a 0)
    hi he n
  simp only [alt_term,zero_pow (by omega : n ≠ 0),sub_zero] at hv
  unfold values at hv
  rw [alt_sub,alt_const,zero_pow (by omega : n ≠ 0),mul_zero,sub_zero] at hv
  exact hv.symm

theorem lin_bound {a : ℝ} (ha : 1/2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ values (lin a) n ∧ Real.log n * values (lin a) n ≤ 16/Real.sqrt n := by
  have hh : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ ray a t * (1-fade t)^n := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h : 0 ≤ 1-fade t := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le))
    unfold ray
    positivity
  rw [lin_atom ha hn]
  refine ⟨integral_nonneg_of_ae hh, ?_⟩
  rw [← integral_const_mul]
  refine le_trans ?_ (slope_bound hn).2
  refine integral_mono_of_nonneg ?_ (slope_bound hn).1 ?_
  · exact hh.mono fun _ h => mul_nonneg (Real.log_natCast_nonneg _) h
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact ray_to_slope ha ht hn

end NewtonGate

#print axioms NewtonGate.lin_atom
#print axioms NewtonGate.lin_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem split_data (n : ℕ) :
    values data n = values (lin (3/4)) n + values (lin (1/2)) n - values zlog n := by
  have he : data = fun y => lin (3/4) y + lin (1/2) y - zlog y := by
    funext y
    unfold data lin zlog
    ring
  rw [he]
  unfold values
  rw [alt_sub,alt_add]

theorem price_estimate {n : ℕ} (hn : 2 ≤ n) :
    -32/Real.sqrt n ≤ Real.log n * Real.log (price n:ℝ) ∧
      Real.log n * Real.log (price n:ℝ) ≤ 240/Real.sqrt n := by
  have h : 1 ≤ n := by omega
  obtain ⟨ha,ha'⟩ := lin_bound (a := 3/4) (by norm_num) h
  obtain ⟨hb,hb'⟩ := lin_bound le_rfl h
  obtain ⟨hc,hc'⟩ := zlog_bound h
  have he := split_data n
  rw [data_log hn] at he
  have hl := Real.log_natCast_nonneg n
  rw [show Real.log (price n:ℝ) = values zlog n - values (lin (3/4)) n -
        values (lin (1/2)) n by linarith, mul_sub, mul_sub]
  constructor
  · rw [show (-32:ℝ)/Real.sqrt n = -(16/Real.sqrt n) - 16/Real.sqrt n by ring]
    linarith [mul_nonneg hl hc]
  · linarith [mul_nonneg hl ha, mul_nonneg hl hb]

theorem price_bound {n : ℕ} (hn : 2 ≤ n) :
    |Real.log (price n:ℝ)| ≤ 240/(Real.sqrt n*Real.log n) := by
  have hh : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  obtain ⟨hl,hu⟩ := price_estimate hn
  rw [← div_div, le_div_iff₀ (Real.log_pos hh), mul_comm, ← abs_of_pos (Real.log_pos hh),
    ← abs_mul, abs_le]
  refine ⟨le_trans ?_ hl,hu⟩
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

#check price_estimate
#check price_bound

end NewtonGate

#print axioms NewtonGate.split_data
#print axioms NewtonGate.price_estimate
#print axioms NewtonGate.price_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def half (n : ℕ) := rise n (1/2)

theorem half_pos (n : ℕ) : 0 < half n := rise_pos (by norm_num) _

theorem half_step (n : ℕ) : half (n+1) =
    ((n:ℝ)+1)⁻¹ * (((n:ℝ)+1/2) * half n) := rise_step n (1/2)

theorem half_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), half j = (2*(n:ℝ)+1)*half n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1), ih,half_step,Nat.cast_succ]
    field_simp

theorem half_lower {n : ℕ} (hn : 1 ≤ n) : 1 ≤ 4*(n:ℝ)*(half n)^2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (1:ℕ) = 0+1 by rfl,half_step]
    norm_num [half,rise]
  | succ n hn ih =>
    have h : 4*(↑(n+1:ℕ):ℝ)*(half (n+1))^2 =
        4*(n:ℝ)*(half n)^2 + (half n)^2/((n:ℝ)+1) := by
      rw [half_step, Nat.cast_succ]
      field_simp
      ring
    rw [h]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem half_upper (n : ℕ) : (2*(n:ℝ)+1)*(half n)^2 ≤ 1 := by
  induction n with
  | zero => simp [half,rise]
  | succ n ih =>
    have h : (2*(↑(n+1:ℕ):ℝ)+1)*(half (n+1))^2 =
        (2*(n:ℝ)+1)*(half n)^2 -
          (2*(n:ℝ)+1)*(half n)^2 / (4*((n:ℝ)+1)^2) := by
      rw [half_step,Nat.cast_succ]
      field_simp
      ring
    rw [h]
    exact (sub_le_self _ (by positivity)).trans ih

theorem half_mass (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), half j) * half n ≤ 1 := by
  rw [half_sum,mul_assoc,← sq]
  exact half_upper n

theorem half_sqrt {n : ℕ} (hn : 1 ≤ n) : 1 ≤ 2*half n*Real.sqrt n := by
  have hp := half_pos n
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [one_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
  nlinarith only [half_lower hn]

end NewtonGate

#print axioms NewtonGate.half_sum
#print axioms NewtonGate.half_lower
#print axioms NewtonGate.half_upper
#print axioms NewtonGate.half_mass
#print axioms NewtonGate.half_sqrt
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem half_average {a : ℕ → ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |a n| ≤ ε * half n) :
    Tendsto (fun n => (∑ j ∈ Finset.range (n+1), a j)*half n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha (ε/2) hp)
  let C := ∑ j ∈ Finset.range (N+1), |a j|
  have hh (n : ℕ) (hn : N ≤ n) :
      ∑ j ∈ Finset.range (n+1), |a j| ≤ C + ε/2*(∑ j ∈ Finset.range (n+1), half j) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact le_add_of_nonneg_right (mul_nonneg hp.le
        (Finset.sum_nonneg fun j _ => (half_pos j).le))
    | succ n hn ih =>
      rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1), mul_add,
        ← add_assoc]
      exact add_le_add ih (hN _ (by omega))
  have ht : Tendsto (fun n => C*half n) atTop (𝓝 0) := by
    simpa only [half,mul_zero] using
      (rise_vanish (t := 1/2) (by norm_num) (by norm_num)).const_mul C
  filter_upwards [eventually_ge_atTop N, ht.eventually (gt_mem_nhds hp)] with n hn h
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (half_pos n)]
  calc
    _ ≤ (C + ε/2*(∑ j ∈ Finset.range (n+1), half j))*half n :=
      mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (hh n hn)) (half_pos n).le
    _ < ε := by
      change C*half n < ε/2 at h
      rw [add_mul, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left (half_mass n) hp.le]

theorem price_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, |Real.log (price n:ℝ)| ≤ ε * half n := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop (480/ε)] with n hn h
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have h2 := Real.log_pos h1
  have h3 := half_sqrt (show 1 ≤ n by omega)
  have h4 : 480 ≤ Real.log n * ε := (div_le_iff₀ he).mp h
  have h5 : 0 < (n:ℝ) := by linarith
  refine (price_bound hn).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith only [mul_le_mul h3 h4 (by norm_num) (by
    have h6 := half_pos n
    positivity)]

theorem cumPrice_log (n : ℕ) :
    Real.log (cumPrice n:ℝ) = ∑ j ∈ Finset.range (n+1), Real.log (price j:ℝ) := by
  rw [cumPrice,Rat.cast_prod,Real.log_prod (fun j _ => (price_pos j).ne')]

theorem cumulative_endpoint :
    Tendsto (fun n => Real.log (cumPrice n:ℝ)*rise n (1/2)) atTop (𝓝 0) := by
  simp only [cumPrice_log]
  exact half_average (a := fun n => Real.log (price n:ℝ)) price_small

#check cumulative_endpoint

end NewtonGate

#print axioms NewtonGate.half_average
#print axioms NewtonGate.price_small
#print axioms NewtonGate.cumPrice_log
#print axioms NewtonGate.cumulative_endpoint
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def level : ℕ → ℕ → ℝ
  | 0 => fun n => -Real.log (price n:ℝ)
  | d+1 => cesaro (level d)

def correction (n : ℕ) := level 0 n - values data n
def startValue (x : ℝ) := data x + ∑ n ∈ Finset.range 2, correction n * rise n x

theorem correction_zero {n : ℕ} (hn : 2 ≤ n) : correction n = 0 := by
  rw [correction, level, data_log hn, sub_self]

theorem level_sum {x : ℝ} (hx : 0 < x) (hu : x < 1/2) (d : ℕ) :
    HasSum (fun n => level d n * rise n x) (startValue x / (1-x)^d) := by
  induction d with
  | zero =>
    have hp : HasSum (fun n => correction n * rise n x)
        (∑ n ∈ Finset.range 2, correction n * rise n x) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      simp only [Finset.mem_range,not_lt] at hn
      rw [correction_zero hn, zero_mul]
    rw [pow_zero,div_one]
    refine ((data_series x hx hu).add hp).congr_fun fun n => ?_
    simp only [correction]
    ring
  | succ d ih =>
    rw [pow_succ,← div_div,level]
    exact cesaro_sum hx (by linarith) ih

theorem base_real {x : ℝ} (hx : x < 1/2) :
    (startValue x:ℂ) = sheet x + block correction 2 x := by
  rw [startValue,sheet_real hx]
  simp [block,poly_real]

theorem level_total {x : ℝ} (hx : 0 < x) (hu : x < 1/2) (d : ℕ) :
    total (level d) x = (sheet x + block correction 2 x) / (1-x)^d := by
  have h := Complex.hasSum_ofReal.mpr (level_sum hx hu d)
  simp only [ofReal_mul, ← poly_real,ofReal_div, ofReal_pow,ofReal_sub,ofReal_one,
    base_real hu] at h
  exact h.tsum_eq

theorem level_complete {d : ℕ} (hp : ∀ᶠ n in atTop, 0 ≤ level d n)
    (t : ℝ) (ht : 0 < t) (ht' : t < 3/4) :
    Summable (fun n => level d n * rise n t) := by
  rcases lt_or_ge t (1/2) with h|h
  · exact (level_sum ht h d).summable
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (t+1/4)/2 < 1/2)
  obtain ⟨u,hu,hu'⟩ := exists_between hc'
  refine extend_sum hN (by linarith : 0 < c) hu (level_sum (by linarith) hu' d).summable
    (G := fun z => (sheet z + block correction 2 z)/(1-z)^d) (r := c-1/4)
    ?_ ?_ (by linarith) (by linarith)
  · intro z hz
    obtain ⟨hz1,hz2⟩ := sheet_ball hc' hz
    have hn : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr (fun h0 => by
      rw [← h0, one_re] at hz2
      norm_num at hz2)
    have hd1 := sheet_diff hz1
    have hd2 := block_diff correction 2
    apply DifferentiableAt.differentiableWithinAt
    have hd3 : DifferentiableAt ℂ (fun w => (1-w)^d) z := by fun_prop
    exact (hd1.add (hd2 z)).div hd3 (pow_ne_zero d hn)
  · filter_upwards [lt_mem_nhds (by linarith : 0 < c), gt_mem_nhds hc'] with x hx hx'
    exact level_total hx hx' d

end NewtonGate

#print axioms NewtonGate.level_sum
#print axioms NewtonGate.level_total
#print axioms NewtonGate.level_complete
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem level_identity {d : ℕ} (hp : ∀ᶠ n in atTop, 0 ≤ level d n)
    {z : ℂ} (hz : z.re < 3/4) :
    target z * Complex.exp ((1-z)^d * total (level d) z - block correction 2 z) = 1 := by
  let U := {w : ℂ | w.re < 3/4}
  let f := fun w => target w * Complex.exp
    ((1-w)^d * total (level d) w - block correction 2 w)
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hg : AnalyticOnNhd ℂ target U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw => (target_diff hw).differentiableWithinAt) hU
  have ha : AnalyticOnNhd ℂ (total (level d)) U :=
    total_analytic (by norm_num) (level_complete hp)
  have hf : AnalyticOnNhd ℂ f U := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun z => (1-z)^d) w :=
      (analyticAt_const.sub analyticAt_id).pow _
    exact (hg w hw).mul (((h1.mul (ha w hw)).sub
      ((block_diff correction 2).analyticAt w)).cexp)
  have hm : ((1/4:ℝ):ℂ) ∈ U := by
    change (((1/4:ℝ):ℂ)).re < 3/4
    norm_num
  refine hf.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 1) analyticOnNhd_const (convex_halfSpace_re_lt _).isPreconnected
    hm (near_real (hf _ hm) analyticAt_const ?_) (show z ∈ U from hz)
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1/4),
    gt_mem_nhds (by norm_num : (1/4:ℝ) < 1/2)] with x hx hx'
  have hn : (1:ℂ)-x ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith
  unfold f
  rw [level_total hx hx' d, mul_div_cancel₀ _ (pow_ne_zero d hn),add_sub_cancel_right,
    sheet_real hx',target_real hx']

theorem RH_of_level {d : ℕ} (hp : ∀ᶠ n in atTop, 0 ≤ level d n) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs h0
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
  have hz : (1-s/2).re < 3/4 := by rw [sub_re, one_re, div_ofNat_re]; linarith
  have hh := level_identity hp hz
  rw [target, show point (1-s/2) = s by unfold point; ring,
    regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1, h0] at hh
  simp at hh

theorem W_of_level {d : ℕ} (hp : ∀ᶠ n in atTop, 0 ≤ level d n) : W :=
  W_of_RH (RH_of_level hp)

#check RH_of_level
#check W_of_level

end NewtonGate

#print axioms NewtonGate.level_identity
#print axioms NewtonGate.RH_of_level
#print axioms NewtonGate.W_of_level
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def ticket (N : ℕ) : ℕ → ℕ → ℚ
  | 0 => price
  | d+1 => fun n => (∏ j ∈ Finset.range (n+1), ticket N d j)^((N+1).factorial/(n+1))

def passes (N d : ℕ) : Prop := ∀ n ≤ N, ticket N d n ≤ 1

theorem ticket_pos (N d n : ℕ) : 0 < (ticket N d n:ℝ) := by
  induction d generalizing n with
  | zero => exact price_pos n
  | succ d ih =>
    rw [ticket, Rat.cast_pow, Rat.cast_prod]
    exact pow_pos (Finset.prod_pos fun j _ => ih j) _

theorem ticket_unit {n N : ℕ} (h : n ≤ N) :
    (((N+1).factorial/(n+1):ℕ):ℝ) = ((N+1).factorial:ℝ)/((n:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
  exact_mod_cast Nat.div_mul_cancel
    (Nat.dvd_factorial (Nat.succ_pos n) (Nat.succ_le_succ h))

theorem ticket_log (d : ℕ) {n N : ℕ} (h : n ≤ N) :
    Real.log (ticket N d n:ℝ) = -((N+1).factorial:ℝ)^d * level d n := by
  induction d generalizing n with
  | zero => rw [ticket,level,pow_zero]; ring
  | succ d ih =>
    rw [ticket, Rat.cast_pow, Rat.cast_prod, Real.log_pow,
        Real.log_prod (fun j _ => (ticket_pos N d j).ne'),ticket_unit h]
    rw [Finset.sum_congr rfl (g := fun j => -((N+1).factorial:ℝ)^d * level d j)
      (fun j hj => ih (by simp only [Finset.mem_range] at hj; omega))]
    rw [← Finset.mul_sum, level, cesaro, prefixA, pow_succ]
    ring

theorem ticket_iff (d : ℕ) {n N : ℕ} (h : n ≤ N) :
    ticket N d n ≤ 1 ↔ 0 ≤ level d n := by
  have he : ticket N d n ≤ 1 ↔ Real.log (ticket N d n:ℝ) ≤ 0 := by
    rw [Real.log_nonpos_iff (ticket_pos _ _ _).le]
    norm_cast
  have hp : 0 < ((N+1).factorial:ℝ)^d := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
  rw [he,ticket_log d h,neg_mul,neg_nonpos]
  exact mul_nonneg_iff_of_pos_left hp

theorem passes_iff (N d : ℕ) :
    passes N d ↔ ∀ n ≤ N, 0 ≤ level d n := by
  unfold passes
  exact forall_congr' fun _ => forall_congr' fun h => ticket_iff d h

theorem passes_mono {N d e : ℕ} (h : passes N d) (hle : d ≤ e) :
    passes N e := by
  induction e, hle using Nat.le_induction with
  | base => exact h
  | succ e he ih =>
    rw [passes_iff] at ih ⊢
    intro n hn
    rw [level,cesaro,prefixA]
    refine div_nonneg (Finset.sum_nonneg fun j hj => ih j ?_) (by positivity)
    simp only [Finset.mem_range] at hj
    omega

def finiteDepth : Prop :=
  ∃ D : ℕ, ∀ M : ℕ, ∃ N ≥ M, ∃ d ≤ D, passes N d

theorem RH_of_finiteDepth (h : finiteDepth) : RiemannHypothesis := by
  obtain ⟨D,hD⟩ := h
  apply RH_of_level (d := D)
  filter_upwards with n
  obtain ⟨N,hn,d,hd,hp⟩ := hD n
  exact (passes_iff N D).mp (passes_mono hp hd) n hn

theorem W_of_finiteDepth (h : finiteDepth) : W := W_of_RH (RH_of_finiteDepth h)

#check finiteDepth
#check RH_of_finiteDepth
#check W_of_finiteDepth

end NewtonGate

#print axioms NewtonGate.ticket_pos
#print axioms NewtonGate.ticket_log
#print axioms NewtonGate.ticket_iff
#print axioms NewtonGate.passes_iff
#print axioms NewtonGate.passes_mono
#print axioms NewtonGate.RH_of_finiteDepth
#print axioms NewtonGate.W_of_finiteDepth
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem price_zero : price 0 = 1/4 := by
  norm_num [price,exponent,bern,Nat.factorial]

theorem price_one : price 1 = 60/7 := by
  have hb : bernoulli 4 = -1/30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by norm_num : 4 ≠ 1)).trans bernoulli'_four
  norm_num [price,Finset.prod_range_succ,exponent,bern,Nat.factorial,hb]

theorem base_level_bound (n : ℕ) : 1-256*(n:ℝ) ≤ level 0 n := by
  simp only [level]
  rcases n with _|n
  · rw [price_zero, show ((1/4:ℚ):ℝ) = ((2:ℝ)^2)⁻¹ by norm_num,
      Real.log_inv,Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  rcases n with _|n
  · rw [show 0+1 = (1:ℕ) from rfl,price_one]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 60/7)
    push_cast
    linarith
  have hn : 2 ≤ n.succ.succ := by omega
  have hn' : (2:ℝ) ≤ n.succ.succ := by exact_mod_cast hn
  have hl : (1/2:ℝ) ≤ Real.log n.succ.succ :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hn')
  have hs : 1 ≤ Real.sqrt n.succ.succ := Real.one_le_sqrt.mpr (by linarith)
  have hd : 1/2 ≤ Real.sqrt n.succ.succ * Real.log n.succ.succ := by
    nlinarith
  have h4 := (le_abs_self _).trans (price_bound hn)
  have hu := h4.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num : (0:ℝ) < 1/2) hd)
  linarith

theorem natural_moment (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (j:ℝ)) = (n:ℝ)*((n:ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1),ih,Nat.cast_succ]
    ring

theorem level_bound (d n : ℕ) :
    1-256*(n:ℝ)/2^d ≤ level d n := by
  induction d generalizing n with
  | zero => simpa using base_level_bound n
  | succ d ih =>
    rw [level,cesaro,prefixA]
    calc
      _ = (∑ j ∈ Finset.range (n+1), (1-256*(j:ℝ)/2^d))/((n:ℝ)+1) := by
        rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_succ,← Finset.sum_div,← Finset.mul_sum,natural_moment,
          pow_succ]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ih j) (by positivity)

theorem uniform_pass {N d : ℕ} (h : 256*N ≤ 2^d) : passes N d := by
  rw [passes_iff]
  intro n hn
  refine (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < 2^d)).mpr ?_)).trans
    (level_bound d n)
  exact_mod_cast (Nat.mul_le_mul_left 256 hn).trans h

theorem passes_exist (N : ℕ) : ∃ d, passes N d := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (256*N) (by decide : (1:ℕ) < 2)
  exact ⟨d,uniform_pass hd.le⟩

#check uniform_pass
#check passes_exist

end NewtonGate

#print axioms NewtonGate.price_zero
#print axioms NewtonGate.price_one
#print axioms NewtonGate.base_level_bound
#print axioms NewtonGate.level_bound
#print axioms NewtonGate.uniform_pass
#print axioms NewtonGate.passes_exist
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def cost (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (k : ℕ) :=
  ‖iteratedDeriv k g c‖ / (k.factorial:ℝ) * r ^ k

theorem cost_bound {g : ℂ → ℂ} {c : ℂ} {r A : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall c r))
    (hA : ∀ z ∈ closedBall c r, ‖g z‖ ≤ A) (k : ℕ) :
    cost g c r k ≤ A := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    (hg.diffContOnCl_ball (Set.Subset.refl _)) (fun z hz => hA z (sphere_subset_closedBall hz))
  unfold cost
  have hf : (0:ℝ) < k.factorial := by positivity
  calc
    _ ≤ ((k.factorial:ℝ) * A / r^k) / k.factorial * r^k := by gcongr
    _ = A := by field_simp

theorem cost_scale (g : ℂ → ℂ) (c : ℂ) (k : ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    cost g c r k = cost g c a k * (r/a)^k := by
  unfold cost
  rw [div_pow]
  field_simp

theorem of_cost {g : ℂ → ℂ} {c : ℂ} {r s A : ℝ}
    (hs : 0 < s) (hsr : s < r)
    (hg : DifferentiableOn ℂ g (ball c r))
    (hA : ∀ k, cost g c r k ≤ A) (z : ℂ) (hz : z ∈ closedBall c s) :
    ‖g z‖ ≤ A * (1-s/r)⁻¹ := by
  have hr := hs.trans hsr
  have hq := hasSum_geometric_of_lt_one (div_pos hs hr).le ((div_lt_one hr).mpr hsr)
  have h := hasSum_taylorSeries_on_ball hg (closedBall_subset_ball hsr hz)
  refine h.norm_le_of_bounded (hq.mul_left A) fun k => ?_
  rw [norm_smul, norm_smul, norm_inv,norm_natCast,norm_pow]
  rw [mem_closedBall, dist_eq_norm] at hz
  calc
    _ ≤ (k.factorial:ℝ)⁻¹ * (s^k * ‖iteratedDeriv k g c‖) := by gcongr
    _ = cost g c r k * (s/r)^k := by
      rw [← cost_scale g c k hr]
      unfold cost
      ring
    _ ≤ A * (s/r)^k := mul_le_mul_of_nonneg_right (hA k) (by positivity)

theorem split_cost {a r S K t : ℝ} (ha : 0 < a) (har : a < r)
    (hrS : r < S) (hK : 0 < K) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ ∀ (g : ℂ → ℂ) (c : ℂ) (m k : ℕ) (A : ℝ), 0 ≤ A →
      cost g c a k * (r/a)^k ≤ A + u^m * (r/a)^k →
      cost g c S k ≤ K^m → cost g c r k ≤ A + t^m := by
  have hr := ha.trans har
  have hS := hr.trans hrS
  have hq := (div_lt_one hS).mpr hrS
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (div_pos ht hK) hq
  let u := t / (r/a)^L
  refine ⟨u,by unfold u; positivity,?_⟩
  intro g c m k A hA hu h
  rcases le_total k (L*m) with hk|hk
  · rw [cost_scale g c k ha]
    refine hu.trans (add_le_add_right ?_ _)
    calc
      _ ≤ u^m * (r/a)^(L*m) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (one_le_div ha |>.mpr har.le) hk) (by unfold u; positivity)
      _ = t^m := by rw [pow_mul, ← mul_pow, show u*(r/a)^L=t from div_mul_cancel₀ _ (by positivity)]
  · rw [cost_scale g c k hS]
    refine le_trans ?_ (le_add_of_nonneg_left hA)
    calc
      _ ≤ K^m * (r/S)^(L*m) :=
        mul_le_mul h (pow_le_pow_of_le_one (by positivity) hq.le hk)
          (by positivity) (by positivity)
      _ = (K * (r/S)^L)^m := by rw [pow_mul,mul_pow]
      _ ≤ t^m := pow_le_pow_left₀ (by positivity) ((lt_div_iff₀' hK).mp hL).le _

end NewtonGate

#print axioms NewtonGate.cost_bound
#print axioms NewtonGate.cost_scale
#print axioms NewtonGate.of_cost
#print axioms NewtonGate.split_cost
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

abbrev Family := ℕ → ℂ → ℂ
def held (m : ℕ → ℕ) (g : Family) (U : Set ℂ) (A : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ z ∈ U, ‖g i z‖ ≤ A^(m i+1)
def mild (m : ℕ → ℕ) (g : Family) (U : Set ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ held m g U A
def fast (m : ℕ → ℕ) (g : Family) (U : Set ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → held m g U A

variable {m : ℕ → ℕ} {g f : Family} {U V : Set ℂ} {A B : ℝ}

theorem held.mono (h : held m g U A) (hV : V ⊆ U) : held m g V A := by
  unfold held at *
  filter_upwards [h] with i hi z hz using hi z (hV hz)

theorem mild.mono (h : mild m g U) (hV : V ⊆ U) : mild m g V := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.mono hV⟩

theorem fast.mono (h : fast m g U) (hV : V ⊆ U) : fast m g V :=
  fun a ha => (h a ha).mono hV

theorem absorb {C : ℝ} (hC : 0 ≤ C) (hA : 0 < A) (n : ℕ) :
    C * A^(n+1) ≤ ((1+C)*A)^(n+1) := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((by linarith : C ≤ 1+C).trans (le_self_pow₀ (by linarith) (by omega))) (by positivity)

theorem mild.mul (hg : mild m g U) (hf : mild m f U) :
    mild m (fun i z => g i z * f i z) U := by
  obtain ⟨a,ha,h⟩ := hg
  obtain ⟨b,hb,k⟩ := hf
  refine ⟨a*b,mul_pos ha hb,?_⟩
  unfold held at *
  filter_upwards [h,k] with i hi ki z hz
  rw [norm_mul,mul_pow]
  exact mul_le_mul (hi z hz) (ki z hz) (norm_nonneg _) (by positivity)

theorem mild.add (hg : mild m g U) (hf : mild m f U) :
    mild m (fun i z => g i z + f i z) U := by
  obtain ⟨a,ha,h⟩ := hg
  obtain ⟨b,hb,k⟩ := hf
  refine ⟨(1+2)*(a+b),by positivity,?_⟩
  unfold held at *
  filter_upwards [h,k] with i hi ki z hz
  refine (norm_add_le _ _).trans (le_trans ?_ (absorb (by norm_num) (by positivity) _))
  rw [two_mul]
  exact add_le_add ((hi z hz).trans (pow_le_pow_left₀ ha.le (by linarith) _))
    ((ki z hz).trans (pow_le_pow_left₀ hb.le (by linarith) _))

theorem fast.mul_mild (hg : fast m g U) (hf : mild m f U) :
    fast m (fun i z => g i z * f i z) U := by
  obtain ⟨b,hb,k⟩ := hf
  intro a ha
  have h := hg (a/b) (by positivity)
  unfold held at *
  filter_upwards [h,k] with i hi ki z hz
  rw [norm_mul]
  exact (mul_le_mul (hi z hz) (ki z hz) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← mul_pow, div_mul_cancel₀ _ hb.ne'])

theorem fast.limit {z : ℂ} (hg : fast m g U) (hz : z ∈ U) :
    Tendsto (fun i => g i z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i => hb.trans_le (norm_nonneg _),
    fun b hb => ?_⟩
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hb zero_lt_one)
  obtain ⟨hab,ha1⟩ := lt_min_iff.mp ha'
  filter_upwards [show ∀ᶠ i in atTop, ∀ y ∈ U, ‖g i y‖ ≤ a^(m i+1) from hg a ha] with i hi
  exact (hi z hz).trans_lt ((pow_le_of_le_one ha.le ha1.le (Nat.succ_ne_zero _)).trans_lt hab)

end NewtonGate

#print axioms NewtonGate.held.mono
#print axioms NewtonGate.mild.mono
#print axioms NewtonGate.fast.mono
#print axioms NewtonGate.absorb
#print axioms NewtonGate.mild.mul
#print axioms NewtonGate.mild.add
#print axioms NewtonGate.fast.mul_mild
#print axioms NewtonGate.fast.limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

variable {m : ℕ → ℕ} {g : Family} {c : ℂ} {a b S : ℝ}

theorem enlarge (ha : 0 < a) (hab : a < b) (hbS : b < S)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (closedBall c S))
    (hl : mild m g (closedBall c S)) (hs : fast m g (closedBall c a)) :
    fast m g (closedBall c b) := by
  obtain ⟨K,hK,h⟩ := hl
  obtain ⟨r,hbr,hrS⟩ := exists_between hbS
  have hb := ha.trans hab
  have hr := hb.trans hbr
  have hS := hr.trans hrS
  let C := (1-b/r)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr ((div_lt_one hr).mpr hbr))
  intro A hA
  let t := A/(1+C)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨u,hu,hsp⟩ := split_cost ha (hab.trans hbr) hrS hK ht
  have h' := hs u hu
  unfold held at *
  filter_upwards [h,h'] with i hi hi' z hz
  have hjet (k : ℕ) : cost (g i) c r k ≤ t^(m i+1) := by
    have hsm := cost_bound ha ((hg i).mono
      (closedBall_subset_closedBall (hab.trans hbS).le)) hi' k
    have hlg := cost_bound hS (hg i) hi k
    simpa only [zero_add] using hsp (g i) c (m i+1) k 0 le_rfl
      (by rw [zero_add]; exact mul_le_mul_of_nonneg_right hsm (by positivity)) hlg
  have hd := (hg i).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrS.le))
  refine (of_cost hb hbr hd hjet z hz).trans ?_
  rw [mul_comm]
  have he : (1+C)*t = A := mul_div_cancel₀ _ (by positivity)
  exact (absorb hC.le ht _).trans_eq (by rw [he])

end NewtonGate

#print axioms NewtonGate.enlarge
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def mildAt (m : ℕ → ℕ) (g : Family) (c : ℂ) : Prop := ∃ U ∈ 𝓝 c, mild m g U
def fastAt (m : ℕ → ℕ) (g : Family) (c : ℂ) : Prop := ∃ U ∈ 𝓝 c, fast m g U

variable {m : ℕ → ℕ} {g f : Family} {c : ℂ} {U : Set ℂ}

theorem fastAt.open_set (m : ℕ → ℕ) (g : Family) : IsOpen {z | fastAt m g z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨V,hV,h⟩
  exact Filter.mem_of_superset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV))
    (fun w hw => ⟨V,mem_interior_iff_mem_nhds.mp hw,h⟩)

theorem spread (hu : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ i, DifferentiableOn ℂ (g i) U)
    (hb : ∀ z ∈ U, mildAt m g z) (hz : c ∈ U) (hs : fastAt m g c) :
    ∀ z ∈ U, fastAt m g z := by
  suffices U ⊆ {z | fastAt m g z} from fun _ h => this h
  apply hc.subset_of_closure_inter_subset (fastAt.open_set m g) ⟨c,hz,hs⟩
  rintro z ⟨hzu,hzU⟩
  obtain ⟨V,hV,h⟩ := hb z hzU
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV (hu.mem_nhds hzU))
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.mp hzu (R/8) (by positivity)
  obtain ⟨X,hX,hfast⟩ := (show fastAt m g w from hw)
  obtain ⟨a,ha,hax⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hX
    (ball_mem_nhds w (show 0 < R/8 by positivity)))
  let b := min a (R/8)
  have hb0 := lt_min ha (show 0 < R/8 by positivity)
  have hle : b ≤ R/8 := min_le_right _ _
  have hsub : closedBall w (R/2) ⊆ V ∩ U := by
    refine (closedBall_subset_closedBall' ?_).trans hr
    rw [dist_comm]
    linarith
  have he := enlarge hb0 (show b < R/4 by linarith) (show R/4 < R/2 by linarith)
    (fun i => (hd i).mono (hsub.trans inter_subset_right))
    (h.mono (hsub.trans inter_subset_left))
    (hfast.mono ((closedBall_subset_closedBall (min_le_left a (R/8))).trans
      (hax.trans inter_subset_left)))
  exact ⟨_,closedBall_mem_nhds_of_mem (mem_ball.mpr (show dist z w < R/4 by linarith)),he⟩

theorem mildAt.add (hg : mildAt m g c) (hf : mildAt m f c) :
    mildAt m (fun i z => g i z + f i z) c := by
  obtain ⟨V,hV,h⟩ := hg
  obtain ⟨W,hW,k⟩ := hf
  exact ⟨V ∩ W,inter_mem hV hW,
    (h.mono inter_subset_left).add (k.mono inter_subset_right)⟩

theorem mildAt.mul (hg : mildAt m g c) (hf : mildAt m f c) :
    mildAt m (fun i z => g i z * f i z) c := by
  obtain ⟨V,hV,h⟩ := hg
  obtain ⟨W,hW,k⟩ := hf
  exact ⟨V ∩ W,inter_mem hV hW,
    (h.mono inter_subset_left).mul (k.mono inter_subset_right)⟩

theorem fastAt.mul_mild (hg : fastAt m g c) (hf : mildAt m f c) :
    fastAt m (fun i z => g i z * f i z) c := by
  obtain ⟨V,hV,h⟩ := hg
  obtain ⟨W,hW,k⟩ := hf
  exact ⟨V ∩ W,inter_mem hV hW,
    (h.mono inter_subset_left).mul_mild (k.mono inter_subset_right)⟩

theorem fastAt.limit (h : fastAt m g c) : Tendsto (fun i => g i c) atTop (𝓝 0) := by
  obtain ⟨U,hU,h⟩ := h
  exact h.limit (mem_of_mem_nhds hU)

theorem fastAt.congr (h : fastAt m g c) (he : ∀ᶠ z in 𝓝 c, ∀ i, g i z = f i z) :
    fastAt m f c := by
  obtain ⟨U,hU,h⟩ := h
  refine ⟨_, inter_mem hU he, ?_⟩
  intro A hA
  have h' := h A hA
  unfold held at *
  filter_upwards [h'] with i hi z hz
  rw [← hz.2 i]
  exact hi z hz.1

theorem mildAt.fixed {v : ℂ → ℂ} (hv : ContinuousAt v c) : mildAt m (fun _ => v) c := by
  let C := ‖v c‖+1
  have h : ∀ᶠ z in 𝓝 c, ‖v z‖ < C := hv.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨{z | ‖v z‖ < C},h,1+|C|,by positivity,?_⟩
  unfold held
  filter_upwards with i z hz
  exact (show ‖v z‖ < C from hz).le.trans ((by linarith [le_abs_self C] : C ≤ 1+|C|).trans
    (le_self_pow₀ (by linarith [abs_nonneg C]) (Nat.succ_ne_zero _)))

end NewtonGate

#print axioms NewtonGate.fastAt.open_set
#print axioms NewtonGate.spread
#print axioms NewtonGate.mildAt.add
#print axioms NewtonGate.mildAt.mul
#print axioms NewtonGate.fastAt.mul_mild
#print axioms NewtonGate.fastAt.limit
#print axioms NewtonGate.fastAt.congr
#print axioms NewtonGate.mildAt.fixed
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

variable {m : ℕ → ℕ} {g : Family} {c : ℂ} {U : Set ℂ}

theorem held.derivative {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hd : ∀ i, DifferentiableOn ℂ (g i) (closedBall c R))
    (hg : held m g (closedBall c R) A) :
    held m (fun i => deriv (g i)) (closedBall c (R/2)) ((1+(R/2)⁻¹)*A) := by
  unfold held at *
  filter_upwards [hg] with i hi z hz
  have hs : closedBall z (R/2) ⊆ closedBall c R :=
    closedBall_subset_closedBall' (by rw [mem_closedBall] at hz; linarith)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < R/2) ((hd i).diffContOnCl_ball hs)
    (fun w hw => hi w (hs (sphere_subset_closedBall hw)))
  rw [div_eq_mul_inv,mul_comm] at h
  exact h.trans (absorb (by positivity) hA _)

theorem mildAt.derivative (hu : U ∈ 𝓝 c) (hd : ∀ i, DifferentiableOn ℂ (g i) U)
    (hg : mildAt m g c) : mildAt m (fun i => deriv (g i)) c := by
  obtain ⟨V,hV,A,hA,h⟩ := hg
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV hu)
  have he := (h.mono (hr.trans inter_subset_left)).derivative hR hA
    (fun i => (hd i).mono (hr.trans inter_subset_right))
  exact ⟨_,closedBall_mem_nhds _ (by positivity : 0 < R/2),_,by positivity,he⟩

theorem fastAt.derivative (hu : U ∈ 𝓝 c) (hd : ∀ i, DifferentiableOn ℂ (g i) U)
    (hg : fastAt m g c) : fastAt m (fun i => deriv (g i)) c := by
  obtain ⟨V,hV,h⟩ := hg
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV hu)
  refine ⟨_,closedBall_mem_nhds _ (by positivity : 0 < R/2),?_⟩
  intro A hA
  let K := 1+(R/2)⁻¹
  have hK : 0 < K := by unfold K; positivity
  have hu' : 0 < A/K := by positivity
  have he := ((h (A/K) hu').mono (hr.trans inter_subset_left)).derivative hR hu'
    (fun i => (hd i).mono (hr.trans inter_subset_right))
  rwa [show (1+(R/2)⁻¹)*(A/K)=A from mul_div_cancel₀ _ hK.ne'] at he

theorem fastAt.derivatives (ho : IsOpen U) (hu : c ∈ U)
    (hd : ∀ i, AnalyticOnNhd ℂ (g i) U) (hg : fastAt m g c) (k : ℕ) :
    fastAt m (fun i => iteratedDeriv k (g i)) c := by
  have hh (k : ℕ) (i : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k (g i)) U := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hd i
    | succ j hj =>
      rw [iteratedDeriv_succ]
      exact fun z hz => (hj z hz).deriv
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.derivative (ho.mem_nhds hu)
      (fun i z hz => (hh k i z hz).differentiableAt.differentiableWithinAt)

end NewtonGate

#print axioms NewtonGate.held.derivative
#print axioms NewtonGate.mildAt.derivative
#print axioms NewtonGate.fastAt.derivative
#print axioms NewtonGate.fastAt.derivatives
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def residual (v : ℂ → ℂ) (g : Family) : Family := fun i =>
  deriv v + v * deriv (g i)

variable {m : ℕ → ℕ} {g : Family} {v : ℂ → ℂ} {U : Set ℂ} {c : ℂ}

theorem residual_analytic (hv : AnalyticOnNhd ℂ v U)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U) (i : ℕ) :
    AnalyticOnNhd ℂ (residual v g i) U :=
  fun z hz => (hv z hz).deriv.add ((hv z hz).mul (hg i z hz).deriv)

theorem residual_mild (ho : IsOpen U) (hv : AnalyticOnNhd ℂ v U)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (hb : ∀ z ∈ U, mildAt m g z) (z : ℂ) (hz : z ∈ U) :
    mildAt m (residual v g) z := by
  have hd (i : ℕ) : DifferentiableOn ℂ (g i) U :=
    fun w hw => (hg i w hw).differentiableAt.differentiableWithinAt
  have h := (hb z hz).derivative (ho.mem_nhds hz) hd
  exact (mildAt.fixed (hv z hz).deriv.continuousAt).add
    ((mildAt.fixed (hv z hz).continuousAt).mul h)

theorem residual_zeros (ho : IsOpen U) (hc : c ∈ U) (hv : AnalyticOnNhd ℂ v U)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (hf : fastAt m (residual v g) c) (h0 : v c = 0) :
    ∀ k, iteratedDeriv k v c = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa using h0
    | succ k =>
      have hmul (i : ℕ) : iteratedDeriv k (v * deriv (g i)) c = 0 := by
        rw [iteratedDeriv_mul (hv c hc).contDiffAt (hg i c hc).deriv.contDiffAt]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [ih j (mem_range.mp hj),mul_zero,zero_mul]
      have he : (fun i => iteratedDeriv k (residual v g i) c) =
          fun _ : ℕ => iteratedDeriv (k+1) v c := by
        funext i
        rw [residual,iteratedDeriv_add (hv c hc).deriv.contDiffAt
          ((hv c hc).mul (hg i c hc).deriv).contDiffAt,hmul,add_zero,iteratedDeriv_succ']
      have ht := (hf.derivatives ho hc (residual_analytic hv hg) k).limit
      rw [he] at ht
      exact tendsto_nhds_unique tendsto_const_nhds ht

theorem residual_nonzero (ho : IsOpen U) (hU : IsPreconnected U) (hc : c ∈ U)
    (hv : AnalyticOnNhd ℂ v U) (hn : v c ≠ 0) (hg : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (hb : ∀ z ∈ U, mildAt m g z) (hf : fastAt m (residual v g) c) :
    ∀ z ∈ U, v z ≠ 0 := by
  have hd i : DifferentiableOn ℂ (residual v g i) U :=
    fun w hw => (residual_analytic hv hg i w hw).differentiableAt.differentiableWithinAt
  intro z hz hz0
  have ha := spread ho hU hd (residual_mild ho hv hg hb) hc hf z hz
  have hzero := residual_zeros ho hz hv hg ha hz0
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho _ hz
  have hder : DifferentiableOn ℂ v (ball z r) :=
    fun y hy => (hv y (hr' hy)).differentiableAt.differentiableWithinAt
  have he : v =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    have hs := hasSum_taylorSeries_on_ball hder hw
    simp only [hzero,smul_zero] at hs
    exact hs.unique hasSum_zero
  exact hn (hv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU hz he hc)

end NewtonGate

#print axioms NewtonGate.residual_analytic
#print axioms NewtonGate.residual_mild
#print axioms NewtonGate.residual_zeros
#print axioms NewtonGate.residual_nonzero
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def radialRatio (t u : ℝ) (i : ℕ) := rise i t / rise i u

variable {t u : ℝ}

theorem ratio_down (ht : 0 < t) (htu : t < u) : Antitone (radialRatio t u) := by
  apply antitone_nat_of_succ_le
  intro i
  apply sub_nonneg.mp
  unfold radialRatio
  rw [rise_ratio ht (ht.trans htu)]
  have hu := ht.trans htu
  have h1 := rise_pos ht i
  have h2 := rise_pos hu i
  have h3 := sub_pos.mpr htu
  positivity

theorem ratio_double (ht : 0 < t) (htu : t < u) (hu : u ≤ 1) {n : ℕ} (hn : 0 < n) :
    (1+(u-t)/2) * radialRatio t u (n+n) ≤ radialRatio t u n := by
  let R := radialRatio t u
  have hp := ht.trans htu
  have hp' := sub_pos.mpr htu
  have hr (j : ℕ) : 0 < R j := div_pos (rise_pos ht _) (rise_pos hp _)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : (u-t)/2 * R (n+n) ≤ R n - R (n+n) := by
    calc
      _ = ∑ _i ∈ Finset.range n, (u-t) * R (n+n) / (n+n:ℝ) := by
        rw [Finset.sum_const,card_range,nsmul_eq_mul]
        field_simp
        ring
      _ ≤ ∑ i ∈ Finset.range n, (R (n+i) - R (n+i+1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := mem_range.mp hi
        have hl : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
        have hi' := (ratio_down ht htu (show n+i ≤ n+n by omega))
        unfold R radialRatio
        rw [rise_ratio ht hp, Nat.cast_add]
        exact div_le_div₀ (mul_nonneg hp'.le (hr (n+i)).le)
          (mul_le_mul_of_nonneg_left hi' hp'.le) (by positivity) (by linarith)
      _ = _ := by
        simpa only [← Nat.add_assoc, Nat.add_zero] using
          Finset.sum_range_sub' (fun i => R (n+i)) n
  change (1+(u-t)/2)*R (n+n) ≤ R n
  linarith only [hd]

def dyadicRatio (t u : ℝ) := (1+(u-t)/2)⁻¹

theorem ratio_lt (ht : t < u) : 0 < dyadicRatio t u ∧ dyadicRatio t u < 1 := by
  have h : 1 < 1+(u-t)/2 := by linarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩

theorem ratio_decay (ht : 0 < t) (htu : t < u) (hu : u ≤ 1)
    {k n : ℕ} (hn : 2^k ≤ n) : radialRatio t u n ≤ dyadicRatio t u ^ k := by
  refine (ratio_down ht htu hn).trans ?_
  clear hn
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (ratio_down ht htu (Nat.zero_le 1)).trans_eq (by simp [radialRatio,rise])
  | succ k ih =>
    rw [pow_succ, mul_two,pow_succ',dyadicRatio,
      le_inv_mul_iff₀ (by linarith : 0 < 1+(u-t)/2)]
    exact (ratio_double ht htu hu (by positivity)).trans ih

end NewtonGate

#print axioms NewtonGate.ratio_down
#print axioms NewtonGate.ratio_double
#print axioms NewtonGate.ratio_lt
#print axioms NewtonGate.ratio_decay
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem level_mass {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d N : ℕ,
    (∑ n ∈ Finset.range N, |level d n| * rise n u) ≤ C * 2^d := by
  let a (n : ℕ) := |level 0 n| * rise n u
  have ha : Summable a := by
    refine (level_sum hu hu' 0).summable.abs.congr fun n => ?_
    rw [abs_mul, abs_of_pos (rise_pos hu _)]
  let C := 1 + ∑' i, a i
  have h0 (i : ℕ) : 0 ≤ a i := mul_nonneg (abs_nonneg _) (rise_pos hu _).le
  have hc : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg h0)
  refine ⟨C,hc,?_⟩
  intro d N
  induction d with
  | zero =>
    rw [pow_zero,mul_one]
    exact (ha.sum_le_tsum _ (fun i _ => h0 i)).trans (le_add_of_nonneg_left zero_le_one)
  | succ d ih =>
    let b (n : ℕ) := |level d n|
    calc
      _ ≤ ∑ n ∈ Finset.range N, cesaro b n * rise n u := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (rise_pos hu _).le
        rw [level,cesaro,cesaro,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+1)]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ C * 2^d / (1-u) := by
        rw [le_div_iff₀ (by linarith : 0 < 1-u),cesaro_finite]
        refine (sub_le_self _ (mul_nonneg ?_ (rise_pos hu N).le)).trans ih
        exact sum_nonneg fun _ _ => abs_nonneg _
      _ ≤ C * 2^(d+1) := by
        rw [div_le_iff₀ (by linarith : 0 < 1-u),pow_succ,← mul_assoc,mul_assoc _ 2]
        exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem level_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ d n, |level d n| ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (price_small 1 zero_lt_one)
  let C := 1 + ∑ j ∈ Finset.range N, |level 0 j|
  have hc : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C,by linarith,?_⟩
  intro d
  induction d with
  | zero =>
    intro n
    rcases lt_or_ge n N with hn | hn
    · exact (single_le_sum (f := fun j => |level 0 j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr hn)).trans (le_add_of_nonneg_left zero_le_one)
    have he : half n ≤ 1 :=
      (rise_antitone (by norm_num : (0:ℝ)<1/2) (by norm_num) (Nat.zero_le n)).trans_eq
        (by simp [rise])
    simpa only [level,abs_neg,one_mul] using (hN _ hn).trans
      (show 1*half n ≤ C by linarith)
  | succ d ih =>
    intro n
    rw [level,cesaro,prefixA,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
      div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), C :=
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ih j)
      _ = C * (n+1) := by simp [mul_comm]

end NewtonGate

#print axioms NewtonGate.level_mass
#print axioms NewtonGate.level_cap
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem block_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ d N : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖block (level d) N z‖ ≤ C * N := by
  obtain ⟨C,hC,h⟩ := level_cap
  refine ⟨C,hC,?_⟩
  intro d N z hz
  calc
    _ ≤ ∑ _n ∈ Finset.range N, C := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      rw [norm_mul,norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((norm_poly_le hz _).trans_eq (rise_one _))).trans (h _ _)
    _ = C * N := by simp [mul_comm]

theorem cut_error {t u : ℝ} (ht : 0 < t) (htu : t < u) (hu : u < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d j N : ℕ, 2^j ≤ N → ∀ z : ℂ, ‖z‖ ≤ t →
      ‖block (level d) N z - total (level d) z‖ ≤ dyadicRatio t u ^ j * (C * 2^d) := by
  obtain ⟨C,hC,h⟩ := level_mass (ht.trans htu) hu
  refine ⟨C,hC,?_⟩
  intro d j N hj z hz
  have hm : z ∈ ball (0:ℂ) u := by
    rw [mem_ball,dist_zero_right]
    exact hz.trans_lt htu
  have hc := (block_limit (level_sum (ht.trans htu) hu d).summable).tendsto_at hm
  rw [norm_sub_rev]
  refine le_of_tendsto ((hc.sub_const (block (level d) N z)).norm) ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  change ‖block (level d) M z - block (level d) N z‖ ≤ _
  obtain ⟨K,rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [block,block,sum_range_add,add_sub_cancel_left]
  let q := dyadicRatio t u ^ j
  have hq : 0 ≤ q := (pow_pos (ratio_lt htu).1 _).le
  calc
    _ ≤ ∑ i ∈ Finset.range K, q*(|level d (N+i)| * rise (N+i) u) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul,norm_real,Real.norm_eq_abs,mul_left_comm q]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hr := ratio_decay ht htu (by linarith) (hj.trans (Nat.le_add_right N i))
      exact (norm_poly_le hz _).trans ((div_le_iff₀ (rise_pos (ht.trans htu) (N+i))).mp hr)
    _ ≤ q * (C * 2^d) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hq
      have hh := h d (N+K)
      rw [sum_range_add] at hh
      exact (le_add_of_nonneg_left (sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (rise_pos (ht.trans htu) _).le)).trans hh

end NewtonGate

#print axioms NewtonGate.block_cap
#print axioms NewtonGate.cut_error
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def width (m : ℕ → ℕ) (i : ℕ) := (i+1)*(m i+1)
def wall (m : ℕ → ℕ) (i : ℕ) := 2 ^ width m i
def partialLevel (d m : ℕ → ℕ) : Family := fun i =>
  block (level (d i)) (wall m i)
def wholeLevel (d : ℕ → ℕ) : Family := fun i => total (level (d i))

theorem width_ge (m : ℕ → ℕ) (i : ℕ) : m i ≤ width m i := by
  unfold width
  nlinarith

theorem wall_nested (m : ℕ → ℕ) (i : ℕ) : wall m i ≤ wall (width m) i := by
  unfold wall
  apply Nat.pow_le_pow_right (by decide)
  exact width_ge (width m) i

theorem wall_fast (d m : ℕ → ℕ) (hd : ∀ i, d i ≤ m i)
    {t : ℝ} (ht : 0 < t) (hu : t < 1/2) :
    fast m (fun i z => partialLevel d m i z - wholeLevel d i z) (closedBall (0:ℂ) t) := by
  obtain ⟨u,htu,hu'⟩ := exists_between hu
  obtain ⟨C,hC,hcut⟩ := cut_error ht htu hu'
  obtain ⟨hq,hq'⟩ := ratio_lt htu
  let q := dyadicRatio t u
  have hzero : Tendsto (fun i : ℕ => q^(i+1) * ((1+C)*2)) atTop (𝓝 0) := by
    have hq0 : Tendsto (fun i : ℕ => q^i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
    simpa only [pow_succ,zero_mul] using (hq0.mul_const q).mul_const ((1+C)*2)
  intro A hA
  unfold held
  filter_upwards [hzero.eventually (gt_mem_nhds hA)] with i hi z hz
  rw [mem_closedBall,dist_zero_right] at hz
  refine (hcut (d i) (width m i) (wall m i) le_rfl z hz).trans ?_
  have hc : C*2^(d i) ≤ ((1+C)*2)^(m i+1) :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((hd i).trans (Nat.le_succ _))) hC.le)
      (absorb hC.le (by norm_num) _)
  refine (mul_le_mul_of_nonneg_left hc (pow_nonneg hq.le _)).trans ?_
  rw [width,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq.le _) (by positivity))
    (le_of_lt hi) _

theorem wall_mild (d : ℕ → ℕ) :
    mild (width d) (partialLevel d d) (closedBall (0:ℂ) 1) := by
  obtain ⟨C,hC,h⟩ := block_cap
  refine ⟨(1+C)*2,by positivity,?_⟩
  unfold held
  filter_upwards with i z hz
  rw [mem_closedBall,dist_zero_right] at hz
  refine (h (d i) (wall d i) z hz).trans ?_
  rw [wall,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ _)) hC.le).trans
      (absorb hC.le (by norm_num) _)

def slowDepth : Prop :=
  ∀ B : ℕ, ∃ d N : ℕ, B^(d+1) ≤ N ∧ passes N d

theorem slowDepth.rows (h : slowDepth) :
    ∃ d : ℕ → ℕ, ∀ i n, n < wall (width d) i → 0 ≤ level (d i) n := by
  choose d N hN hp using fun i : ℕ => h (2^((i+2)^2))
  refine ⟨d,?_⟩
  intro i n hn
  have hh := hN i
  rw [← pow_mul] at hh
  apply (passes_iff _ _).mp (hp i) n
  refine hn.le.trans (le_trans ?_ hh)
  apply Nat.pow_le_pow_right (by decide)
  unfold width
  nlinarith [Nat.zero_le (i * d i)]

end NewtonGate

#print axioms NewtonGate.width_ge
#print axioms NewtonGate.wall_nested
#print axioms NewtonGate.wall_fast
#print axioms NewtonGate.wall_mild
#print axioms NewtonGate.slowDepth.rows
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem cost_add_le {f g h : ℂ → ℂ} {k : ℕ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖iteratedDeriv k f c‖ ≤ ‖iteratedDeriv k g c‖ + ‖iteratedDeriv k h c‖) :
    cost f c r k ≤ cost g c r k + cost h c r k := by
  unfold cost
  rw [← add_mul,← add_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h0 (by positivity)) (by positivity)

theorem mixed_bound {p v : ℕ → ℕ} {f g h : Family} {c : ℂ} {a s r S : ℝ}
    (ha : 0 < a) (har : a < r) (hs : 0 < s) (hsr : s < r) (hrS : r < S)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (closedBall c S))
    (hg : ∀ i, DifferentiableOn ℂ (g i) (closedBall c r))
    (hh : ∀ i, DifferentiableOn ℂ (h i) (closedBall c a))
    (hm : mild v f (closedBall c S)) (hn : mild p g (closedBall c r))
    (hk : fast v h (closedBall c a))
    (hc : ∀ i k, ‖iteratedDeriv k (f i) c‖ ≤
                  ‖iteratedDeriv k (g i) c‖ + ‖iteratedDeriv k (h i) c‖) :
    mild p f (closedBall c s) := by
  obtain ⟨K,hK,hF⟩ := hm
  obtain ⟨A,hA,hG⟩ := hn
  obtain ⟨u,hu,hsp⟩ := split_cost ha har hrS hK zero_lt_one
  have hH := hk u hu
  have hr := hs.trans hsr
  have hS := hr.trans hrS
  let C := (1-s/r)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr ((div_lt_one hr).mpr hsr))
  refine ⟨(1+C)*((1+2)*(1+A)),by positivity,?_⟩
  unfold held at *
  filter_upwards [hF,hG,hH] with i hfi hgi hhi z hz
  have hjet (k : ℕ) : cost (f i) c r k ≤ ((1+2)*(1+A))^(p i+1) := by
    have h1 := cost_bound hr (hg i) hgi k
    have h2 := cost_bound ha (hh i) hhi k
    have h3 := cost_bound hS (hf i) hfi k
    have h4 := cost_add_le hr.le (hc i k)
    have h5 : cost (f i) c a k * (r/a)^k ≤ A^(p i+1) + u^(v i+1) * (r/a)^k := by
      rw [← cost_scale (f i) c k ha]
      apply h4.trans
      rw [cost_scale (h i) c k ha r]
      exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    have he := hsp (f i) c (v i+1) k (A^(p i+1)) (by positivity) h5 h3
    rw [one_pow] at he
    refine he.trans (le_trans ?_ (absorb (by norm_num) (by positivity) _))
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ hA.le (by linarith) _)
      (one_le_pow₀ (by linarith))
  have hd := (hf i).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrS.le))
  refine (of_cost hs hsr hd hjet z hz).trans ?_
  rw [mul_comm]
  exact absorb hC.le (by positivity) _

theorem ordered_jets {v : ℕ → ℝ} {c : ℝ} {M N : ℕ} (hc : 0 < c) (hm : M ≤ N)
    (hp : ∀ j < N, 0 ≤ v j) (k : ℕ) :
    ‖iteratedDeriv k (block v M) (c:ℂ)‖ ≤ ‖iteratedDeriv k (block v N) (c:ℂ)‖ := by
  let w (n : ℕ) := if n < N then v n else 0
  have hw (n : ℕ) : 0 ≤ w n := by
    unfold w
    split_ifs with h
    · exact hp _ h
    · exact le_rfl
  have he (l : ℕ) (h : l ≤ N) : block v l = block w l := by
    funext z
    exact sum_congr rfl fun j hj => by simp [w,(mem_range.mp hj).trans_le h]
  have h0 := block_mono w hc (N := 0) (fun i _ => hw i) k (Nat.zero_le M)
  have hz : 0 ≤ iteratedDeriv k (block w M) (c:ℂ) := by
    have he' : block w 0 = (fun _ => 0) := by funext z; simp [block]
    rw [he'] at h0
    simpa [iteratedDeriv_const] using h0
  have h1 := block_mono w hc (fun i _ => hw i) k hm
  rw [he M hm,he N le_rfl]
  have h2 := (Complex.le_def.mp h1).1
  rwa [eq_coe_norm_of_nonneg hz,eq_coe_norm_of_nonneg (hz.trans h1),ofReal_re,ofReal_re] at h2

end NewtonGate

#print axioms NewtonGate.cost_add_le
#print axioms NewtonGate.mixed_bound
#print axioms NewtonGate.ordered_jets
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def numer (z : ℂ) := sheet z + block correction 2 z
def model (d : ℕ → ℕ) : Family := fun i z => numer z / (1-z)^(d i)

theorem numer_diff {c : ℝ} (hc : c < 1/2) :
    DifferentiableOn ℂ numer (ball (c:ℂ) (c-1/4)) := by
  intro z hz
  exact ((sheet_diff (sheet_ball hc hz).1).add
    (block_diff correction 2 z)).differentiableWithinAt

theorem model_diff (d : ℕ → ℕ) {c : ℝ} (hc : c < 1/2) (i : ℕ) :
    DifferentiableOn ℂ (model d i) (ball (c:ℂ) (c-1/4)) := by
  intro z hz
  have ht := (sheet_ball hc hz).2
  have hn : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr (fun h => by
    rw [← h,one_re] at ht
    norm_num at ht)
  have hd : DifferentiableAt ℂ (fun w => (1-w)^(d i)) z := by fun_prop
  exact (((numer_diff hc).differentiableAt (isOpen_ball.mem_nhds hz)).div
    hd (pow_ne_zero _ hn)).differentiableWithinAt

theorem model_mild (d : ℕ → ℕ) {c r : ℝ} (hc : c < 1/2) (hr : r < c-1/4) :
    mild d (model d) (closedBall (c:ℂ) r) := by
  have hs : closedBall (c:ℂ) r ⊆ ball (c:ℂ) (c-1/4) := closedBall_subset_ball hr
  obtain ⟨K,hK⟩ := (isCompact_closedBall (c:ℂ) r).exists_bound_of_continuousOn
    ((numer_diff hc).continuousOn.mono hs)
  refine ⟨(1+|K|)*4,by positivity,?_⟩
  unfold held
  filter_upwards with i z hz
  have hrz := (sheet_ball hc (hs hz)).2
  have hl : 1/4 ≤ ‖1-z‖ := by
    have hh := re_le_norm (1-z)
    rw [sub_re,one_re] at hh
    linarith
  have ht : ‖1-z‖⁻¹ ≤ 4 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/4) hl
    norm_num [one_div] at hh
    exact hh
  rw [model,norm_div,norm_pow,div_eq_mul_inv,← inv_pow]
  refine (mul_le_mul ((hK z hz).trans (le_abs_self K))
    ((pow_le_pow_left₀ (by positivity) ht (d i)).trans
       (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ _)))
    (by positivity) (by positivity)).trans ?_
  exact absorb (abs_nonneg _) (by norm_num) _

theorem agree (d : ℕ → ℕ) {c : ℝ} (hp : 1/4 < c) (hc : c < 1/2) :
    ∀ᶠ z in 𝓝 (c:ℂ), ∀ i, wholeLevel d i z = model d i z := by
  let U := ball (c:ℂ) (c-1/4) ∩ {z : ℂ | z.re < 1/2}
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
  have hU : IsPreconnected U :=
    ((convex_ball (c:ℂ) _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hm : (c:ℂ) ∈ U := ⟨mem_ball_self (by linarith),by simpa using hc⟩
  filter_upwards [ho.mem_nhds hm] with z hz i
  have hu : AnalyticOnNhd ℂ (wholeLevel d i) U := fun w hw =>
    total_analytic (r := 1/2) (a := level (d i)) (by norm_num)
      (fun _ ht hu => (level_sum ht hu _).summable) w hw.2
  have hv : AnalyticOnNhd ℂ (model d i) U :=
    ((model_diff d hc i).mono inter_subset_left).analyticOnNhd ho
  refine hu.eqOn_of_preconnected_of_eventuallyEq hv hU hm
    (near_real (hu _ hm) (hv _ hm) ?_) hz
  filter_upwards [lt_mem_nhds (show 0 < c by linarith), gt_mem_nhds hc] with x hx hx'
  exact level_total hx hx' _

theorem trunc_close (d m : ℕ → ℕ) (hd : ∀ i, d i ≤ m i)
    {c : ℝ} (hp : 1/4 < c) (hc : c < 1/2) :
    fastAt m (fun i z => partialLevel d m i z - model d i z) (c:ℂ) := by
  obtain ⟨t,hct,ht⟩ := exists_between hc
  have hz : (c:ℂ) ∈ ball (0:ℂ) t := by
    rwa [mem_ball,dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < c)]
  have h := wall_fast d m hd (show 0 < t by linarith) ht
  refine fastAt.congr ⟨_,closedBall_mem_nhds_of_mem hz,h⟩ ?_
  filter_upwards [agree d hp hc] with z hz i
  rw [hz i]

end NewtonGate

#print axioms NewtonGate.numer_diff
#print axioms NewtonGate.model_diff
#print axioms NewtonGate.model_mild
#print axioms NewtonGate.agree
#print axioms NewtonGate.trunc_close
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def goodRows (d : ℕ → ℕ) : Prop :=
  ∀ i n, n < wall (width d) i → 0 ≤ level (d i) n

theorem partial_diff (d m : ℕ → ℕ) (i : ℕ) :
    Differentiable ℂ (partialLevel d m i) :=
  block_diff _ _

theorem goodRows.local_bound {d : ℕ → ℕ} (hd : goodRows d)
    {c s r : ℝ} (hp : 1/4 < c) (hc : c < 1/2) (hs : 0 < s)
    (hsr : s < r) (hr : r < c-1/4) :
    mild d (partialLevel d d) (closedBall (c:ℂ) s) := by
  let F := partialLevel d (width d)
  let E : Family := fun i z => F i z - model d i z
  obtain ⟨U,hU,h⟩ := trunc_close d (width d) (width_ge d) hp hc
  obtain ⟨a,ha,haU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let w := min a s
  have hw := lt_min ha hs
  have hwr : w < r := lt_of_le_of_lt (min_le_right _ _) hsr
  have hr' : r < 1-c := by linarith
  have hg (i : ℕ) : DifferentiableOn ℂ (model d i) (closedBall (c:ℂ) r) :=
    (model_diff d hc i).mono (closedBall_subset_ball hr)
  have he (i : ℕ) : DifferentiableOn ℂ (E i) (closedBall (c:ℂ) w) :=
    ((partial_diff d (width d) i).differentiableOn.sub (hg i)).mono
      (closedBall_subset_closedBall hwr.le)
  have hu : closedBall (c:ℂ) (1-c) ⊆ closedBall (0:ℂ) 1 := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < c)]
    linarith
  refine mixed_bound hw hwr hs hsr hr'
    (fun i => (partial_diff d d i).differentiableOn) hg he
    ((wall_mild d).mono hu) (model_mild d hc hr)
    (h.mono ((closedBall_subset_closedBall (min_le_left a s)).trans haU)) ?_
  intro i k
  have hc' : (c:ℂ) ∈ ball (c:ℂ) (c-1/4) := mem_ball_self (by linarith)
  have hm := (model_diff d hc i).analyticOnNhd isOpen_ball (c:ℂ) hc'
  have hj : iteratedDeriv k (E i) (c:ℂ) =
      iteratedDeriv k (F i) (c:ℂ) - iteratedDeriv k (model d i) (c:ℂ) :=
    iteratedDeriv_sub ((partial_diff d (width d) i).analyticAt _).contDiffAt hm.contDiffAt
  refine (ordered_jets (by linarith : 0 < c) (wall_nested d i) (hd i) k).trans ?_
  rw [hj]
  exact norm_le_norm_add_norm_sub' _ _

theorem goodRows.real_bound {d : ℕ → ℕ} (hd : goodRows d)
    {t : ℝ} (ht : 1/2 ≤ t) (ht' : t < 3/4) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, ‖partialLevel d d i t‖ ≤ A^(d i+1) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (t+1/4)/2 < 1/2)
  obtain ⟨r,hr,hr'⟩ := exists_between (by linarith : t-c < c-1/4)
  obtain ⟨A,hA,h⟩ := hd.local_bound (by linarith) hc' (by linarith) hr hr'
  have he : (t:ℂ) ∈ closedBall (c:ℂ) (t-c) := by
    rw [mem_closedBall, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ t-c)]
  exact ⟨A,hA,Filter.Eventually.mono h fun i hi => hi _ he⟩

end NewtonGate

#print axioms NewtonGate.partial_diff
#print axioms NewtonGate.goodRows.local_bound
#print axioms NewtonGate.goodRows.real_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem block_estimate {a : ℕ → ℝ} {M : ℕ} {t C : ℝ} {z : ℂ}
    (hp : ∀ i < M, 0 ≤ a i) (ht : 0 < t)
    (h : ∀ i, ‖poly i z‖ ≤ C * rise i t) :
    ‖block a M z‖ ≤ C * ‖block a M t‖ := by
  have he : block a M t = ((∑ i ∈ Finset.range M, a i * rise i t : ℝ) : ℂ) := by
    simp [block,poly_real]
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sum_nonneg (fun i hi => mul_nonneg (hp i (mem_range.mp hi)) (rise_pos ht i).le))]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i (mem_range.mp hi)),
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h i) (hp i (mem_range.mp hi))

theorem goodRows.half_plane {d : ℕ → ℕ} (hd : goodRows d)
    {z : ℂ} (hz : z.re < 3/4) :
    mildAt d (partialLevel d d) z := by
  obtain ⟨t,ht,ht'⟩ := exists_between (show max z.re (1/2) < 3/4 by
    exact max_lt hz (by norm_num))
  obtain ⟨hz',ht0⟩ := max_lt_iff.mp ht
  obtain ⟨b,hb,hb'⟩ := exists_between hz'
  obtain ⟨A,hA,h⟩ := hd.real_bound ht0.le ht'
  have ht1 : 0 < t := by linarith
  obtain ⟨K,hK⟩ := rect_bound ht1 hb' (show 0 < ‖z‖+1 by positivity)
  let U := {w : ℂ | w.re < b} ∩ {w : ℂ | ‖w‖ < ‖z‖+1}
  have ho : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  refine ⟨U,ho.mem_nhds ⟨hb,lt_add_one ‖z‖⟩,(1+|K|)*A,by positivity,?_⟩
  unfold held
  filter_upwards [h] with i hi w hw
  have hp (j : ℕ) (hj : j < wall d i) := hd i j (hj.trans_le (wall_nested d i))
  have hh (j : ℕ) : ‖poly j w‖ ≤ |K| * rise j t :=
    (hK w hw.1 hw.2 _).trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (rise_pos ht1 _).le)
  exact (block_estimate hp ht1 hh).trans
    ((mul_le_mul_of_nonneg_left hi (abs_nonneg K)).trans (absorb (abs_nonneg K) hA _))

def lifted (d : ℕ → ℕ) : Family := fun i z =>
  (1-z)^(d i) * partialLevel d d i z - block correction 2 z

theorem lifted_diff (d : ℕ → ℕ) (i : ℕ) : Differentiable ℂ (lifted d i) :=
  (((differentiable_const (1:ℂ)).sub differentiable_id).pow _).mul
    (partial_diff d d i) |>.sub (block_diff correction 2)

theorem powers_mild (d : ℕ → ℕ) (c : ℂ) :
    mildAt d (fun i z => (1-z)^(d i)) c := by
  let C := ‖1-c‖+1
  have h1 : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  have h : ∀ᶠ z in 𝓝 c, ‖1-z‖ < C :=
    ((continuousAt_const.sub continuousAt_id).norm).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨{z | ‖1-z‖ < C},h,C,by linarith,?_⟩
  unfold held
  filter_upwards with i z hz
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) _).trans
    (pow_le_pow_right₀ h1 (Nat.le_succ _))

theorem goodRows.lifted_mild {d : ℕ → ℕ} (hd : goodRows d)
    {z : ℂ} (hz : z.re < 3/4) : mildAt d (lifted d) z := by
  have h := (powers_mild d z).mul (hd.half_plane hz)
  have hb : ContinuousAt (fun w => -block correction 2 w) z :=
    (block_diff correction 2).continuous.continuousAt.neg
  unfold lifted
  simpa only [sub_eq_add_neg] using h.add (mildAt.fixed hb)

end NewtonGate

#print axioms NewtonGate.block_estimate
#print axioms NewtonGate.goodRows.half_plane
#print axioms NewtonGate.lifted_diff
#print axioms NewtonGate.powers_mild
#print axioms NewtonGate.goodRows.lifted_mild
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem local_log {u v : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (ho : IsOpen U) (hc : c ∈ U)
    (hu : DifferentiableOn ℂ u U) (hv : DifferentiableOn ℂ v U)
    (he : (fun z => v z * Complex.exp (u z)) =ᶠ[𝓝 c] fun _ => 1) :
    ∀ᶠ z in 𝓝 c, deriv v z + v z * deriv u z = 0 := by
  have hg : ∀ᶠ z in 𝓝 c, (fun w => v w * Complex.exp (u w)) =ᶠ[𝓝 z] fun _ => 1 :=
    he.eventually_nhds
  filter_upwards [ho.mem_nhds hc,hg] with z hz he'
  have h1 := (hv.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h2 := (hu.differentiableAt (ho.mem_nhds hz)).hasDerivAt.cexp
  have h3 : deriv (fun w => v w * Complex.exp (u w)) z =
      deriv v z * Complex.exp (u z) + v z * (Complex.exp (u z)*deriv u z) :=
    (h1.mul h2).deriv
  rw [he'.deriv_eq,deriv_const] at h3
  apply (mul_eq_zero.mp (show (deriv v z + v z * deriv u z) * Complex.exp (u z) = 0 by
    rw [h3]
    ring)).resolve_right
  exact Complex.exp_ne_zero _

theorem local_residual {u v : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {d : ℕ → ℕ}
    {g : Family} (ho : IsOpen U) (hc : c ∈ U)
    (hu : DifferentiableOn ℂ u U) (hv : DifferentiableOn ℂ v U)
    (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (he : (fun z => v z * Complex.exp (u z)) =ᶠ[𝓝 c] fun _ => 1)
    (h : fastAt d (fun i z => g i z - u z) c) :
    fastAt d (residual v g) c := by
  have h1 := h.derivative (ho.mem_nhds hc) (fun i => (hg i).sub hu)
  have h2 : mildAt d (fun _ => v) c :=
    mildAt.fixed ((hv.differentiableAt (ho.mem_nhds hc)).continuousAt)
  refine (h1.mul_mild h2).congr ?_
  filter_upwards [ho.mem_nhds hc,local_log ho hc hu hv he] with z hz he' i
  have h3 : deriv (fun w => g i w - u w) z = deriv (g i) z - deriv u z :=
    (((hg i).differentiableAt (ho.mem_nhds hz)).hasDerivAt.sub
      (hu.differentiableAt (ho.mem_nhds hz)).hasDerivAt).deriv
  change deriv (fun w => g i w - u w) z * v z = deriv v z + v z * deriv (g i) z
  rw [h3,eq_neg_of_add_eq_zero_left he']
  ring

theorem local_lift (d : ℕ → ℕ) {c : ℝ} (hp : 1/4 < c) (hc : c < 1/2) :
    fastAt d (fun i z => lifted d i z - sheet z) (c:ℂ) := by
  have hh := (trunc_close d d (fun _ => le_rfl) hp hc).mul_mild (powers_mild d c)
  refine hh.congr ?_
  filter_upwards [ball_mem_nhds (c:ℂ) (show 0 < c-1/4 by linarith)] with z hz i
  have ht := (sheet_ball hc hz).2
  have hn : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr (fun h => by
    rw [← h,one_re] at ht
    norm_num at ht)
  rw [model,numer,lifted,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  ring

end NewtonGate

#print axioms NewtonGate.local_log
#print axioms NewtonGate.local_residual
#print axioms NewtonGate.local_lift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem at_origin (d : ℕ → ℕ) :
    fastAt d (residual target (lifted d)) ((3/8:ℝ):ℂ) := by
  let c : ℝ := 3/8
  have hc : c < 1/2 := by unfold c; norm_num
  have hp : 1/4 < c := by unfold c; norm_num
  let U := ball (c:ℂ) (c-1/4)
  have ho : IsOpen U := isOpen_ball
  have hm : (c:ℂ) ∈ U := mem_ball_self (by linarith)
  have hu : DifferentiableOn ℂ sheet U := fun z hz =>
    (sheet_diff (sheet_ball hc hz).1).differentiableWithinAt
  have hv : DifferentiableOn ℂ target U := fun z hz =>
    (target_diff (sheet_ball hc hz).2).differentiableWithinAt
  have ha : AnalyticAt ℂ (fun z => target z * Complex.exp (sheet z)) (c:ℂ) :=
    (hv.analyticOnNhd ho _ hm).mul (hu.analyticOnNhd ho _ hm).cexp
  have he : (fun z => target z * Complex.exp (sheet z)) =ᶠ[𝓝 (c:ℂ)] fun _ => 1 := by
    refine near_real ha analyticAt_const ?_
    filter_upwards [gt_mem_nhds hc] with x hx
    rw [sheet_real hx,target_real hx]
  exact local_residual ho hm hu hv (fun i => (lifted_diff d i).differentiableOn)
    he (local_lift d hp hc)

theorem no_zero_of_slowDepth (h : slowDepth) {z : ℂ} (hz : z.re < 3/4) :
    target z ≠ 0 := by
  obtain ⟨d,hd⟩ := h.rows
  have hg : goodRows d := hd
  let U := {w : ℂ | w.re < 3/4}
  have ho : IsOpen U := isOpen_lt continuous_re continuous_const
  have hv : AnalyticOnNhd ℂ target U := DifferentiableOn.analyticOnNhd
    (fun _ hw => (target_diff hw).differentiableWithinAt) ho
  have hm : ((3/8:ℝ):ℂ) ∈ U := by norm_num [U]
  have hn : target ((3/8:ℝ):ℂ) ≠ 0 := by
    intro hh
    have he := target_real (by norm_num : (3/8:ℝ) < 1/2)
    rw [hh,zero_mul] at he
    exact zero_ne_one he
  exact residual_nonzero ho (convex_halfSpace_re_lt _).isPreconnected hm hv hn
    (fun i w _ => (lifted_diff d i).analyticAt w)
    (fun _ hw => hg.lifted_mild hw) (at_origin d) z hz

theorem RH_of_slowDepth (h : slowDepth) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs h0
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
  have hz : (1-s/2).re < 3/4 := by rw [sub_re,one_re,div_ofNat_re]; linarith
  apply no_zero_of_slowDepth h hz
  rw [target,show point (1-s/2) = s by unfold point; ring,
      regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1,h0]
  simp

theorem W_of_slowDepth (h : slowDepth) : W := W_of_RH (RH_of_slowDepth h)

theorem RH_of_unbounded_bases
    (h : ∀ B : ℕ, ∃ d N : ℕ, B^(d+1) ≤ N ∧ ∀ n ≤ N, ticket N d n ≤ 1) :
    RiemannHypothesis := RH_of_slowDepth h

#check RH_of_unbounded_bases
#check W_of_slowDepth

end NewtonGate

#print axioms NewtonGate.at_origin
#print axioms NewtonGate.no_zero_of_slowDepth
#print axioms NewtonGate.RH_of_slowDepth
#print axioms NewtonGate.W_of_slowDepth
#print axioms NewtonGate.RH_of_unbounded_bases
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def debtTerm (d n : ℕ) := |level d n| - level d n

def debt (d N : ℕ) := ∑ n ∈ Finset.range N, debtTerm d n * rise n (3/4)

def chargeRows (d : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i, debt (d i) (wall (width d) i) ≤ K^(d i+1)

def unsigned (d m : ℕ → ℕ) : Family := fun i =>
  block (fun n => |level (d i) n|) (wall m i)

def changeBlock (d : ℕ → ℕ) : Family := fun i =>
  block (debtTerm (d i)) (wall (width d) i)

theorem debt_pos (d n : ℕ) : 0 ≤ debtTerm d n :=
  sub_nonneg.mpr (le_abs_self _)

theorem debt_mono (d : ℕ) : Monotone (debt d) := by
  intro N M h
  exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => mul_nonneg (debt_pos _ _) (rise_pos (by norm_num) i).le)

theorem chargeRows.change {d : ℕ → ℕ} (hd : chargeRows d) {c r : ℝ}
    (hc : 0 < c) (hr : c+r ≤ 3/4) :
    mild d (changeBlock d) (closedBall (c:ℂ) r) := by
  obtain ⟨K,hK,h⟩ := hd
  refine ⟨K,hK,?_⟩
  unfold held
  filter_upwards with i z hz
  have h1 : ‖z‖ ≤ 3/4 := by
    have hh := norm_le_norm_add_norm_sub' z (c:ℂ)
    rw [norm_real,Real.norm_eq_abs,abs_of_pos hc] at hh
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith
  refine le_trans ?_ (h i)
  unfold changeBlock debt block
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (debt_pos _ _)]
  exact mul_le_mul_of_nonneg_left (norm_poly_le h1 n) (debt_pos _ _)

theorem unsigned_mild (d : ℕ → ℕ) :
    mild (width d) (unsigned d d) (closedBall (0:ℂ) 1) := by
  obtain ⟨C,hC,h⟩ := level_cap
  refine ⟨(1+C)*2,by positivity,?_⟩
  unfold held
  filter_upwards with i z hz
  rw [mem_closedBall,dist_zero_right] at hz
  unfold unsigned block
  calc
    _ ≤ ∑ _j ∈ Finset.range (wall d i), C := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((norm_poly_le hz _).trans_eq (rise_one _))).trans (h _ _)
    _ = C * 2^(width d i) := by simp [wall,mul_comm]
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ _)) hC.le).trans
        (absorb hC.le (by norm_num) _)

theorem combined (d : ℕ → ℕ) (i : ℕ) :
    (model d i + changeBlock d i) + (partialLevel d (width d) i - model d i) =
      unsigned d (width d) i := by
  rw [show ∀ a b c : ℂ → ℂ, (a+b)+(c-a)=b+c by intros; abel]
  funext z
  simp only [Pi.add_apply,changeBlock,partialLevel,unsigned,block]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [debtTerm,ofReal_sub,sub_mul]
  abel

end NewtonGate

#print axioms NewtonGate.debt_pos
#print axioms NewtonGate.debt_mono
#print axioms NewtonGate.chargeRows.change
#print axioms NewtonGate.unsigned_mild
#print axioms NewtonGate.combined
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem chargeRows.local_bound {d : ℕ → ℕ} (hd : chargeRows d)
    {c s r : ℝ} (hp : 1/4 < c) (hc : c < 1/2) (hs : 0 < s)
    (hsr : s < r) (hr : r < c-1/4) :
    mild d (unsigned d d) (closedBall (c:ℂ) s) := by
  let F := partialLevel d (width d)
  let E : Family := fun i z => F i z - model d i z
  obtain ⟨U,hU,h⟩ := trunc_close d (width d) (width_ge d) hp hc
  obtain ⟨a,ha,haU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let w := min a s
  have hw := lt_min ha hs
  have hwr : w < r := lt_of_le_of_lt (min_le_right _ _) hsr
  have hr' : r < 1-c := by linarith
  have hg (i : ℕ) : DifferentiableOn ℂ (model d i) (closedBall (c:ℂ) r) :=
    (model_diff d hc i).mono (closedBall_subset_ball hr)
  have he (i : ℕ) : DifferentiableOn ℂ (E i) (closedBall (c:ℂ) w) :=
    ((partial_diff d (width d) i).differentiableOn.sub (hg i)).mono
      (closedBall_subset_closedBall hwr.le)
  have hu : closedBall (c:ℂ) (1-c) ⊆ closedBall (0:ℂ) 1 := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < c)]
    linarith
  have hq (i : ℕ) : Differentiable ℂ (changeBlock d i) := block_diff _ _
  have hu' (i : ℕ) : Differentiable ℂ (unsigned d d i) := block_diff _ _
  refine mixed_bound (g := fun i => model d i + changeBlock d i) hw hwr hs hsr hr'
    (fun i => (hu' i).differentiableOn) (fun i => (hg i).add (hq i).differentiableOn) he
    ((unsigned_mild d).mono hu)
    ((model_mild d hc hr).add (hd.change (by linarith) (by linarith)))
    (h.mono ((closedBall_subset_closedBall (min_le_left a s)).trans haU)) ?_
  intro i k
  have hc' : (c:ℂ) ∈ ball (c:ℂ) (c-1/4) := mem_ball_self (by linarith)
  have hm := (model_diff d hc i).analyticOnNhd isOpen_ball (c:ℂ) hc'
  have h1 : AnalyticAt ℂ (model d i + changeBlock d i) (c:ℂ) :=
    hm.add ((hq i).analyticAt _)
  have h2 : AnalyticAt ℂ (partialLevel d (width d) i - model d i) (c:ℂ) :=
    ((partial_diff d (width d) i).analyticAt _).sub hm
  refine (ordered_jets (v := fun n => |level (d i) n|) (by linarith : 0 < c)
    (wall_nested d i) (fun _ _ => abs_nonneg _) k).trans ?_
  change ‖iteratedDeriv k (unsigned d (width d) i) (c:ℂ)‖ ≤ _
  rw [← combined, iteratedDeriv_add h1.contDiffAt h2.contDiffAt]
  exact norm_add_le _ _

theorem chargeRows.real_bound {d : ℕ → ℕ} (hd : chargeRows d)
    {t : ℝ} (ht : 1/2 ≤ t) (ht' : t < 3/4) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, ‖unsigned d d i t‖ ≤ A^(d i+1) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (t+1/4)/2 < 1/2)
  obtain ⟨r,hr,hr'⟩ := exists_between (by linarith : t-c < c-1/4)
  obtain ⟨A,hA,h⟩ := hd.local_bound (by linarith) hc' (by linarith) hr hr'
  have he : (t:ℂ) ∈ closedBall (c:ℂ) (t-c) := by
    rw [mem_closedBall, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ t-c)]
  exact ⟨A,hA,Filter.Eventually.mono h fun i hi => hi _ he⟩

end NewtonGate

#print axioms NewtonGate.chargeRows.local_bound
#print axioms NewtonGate.chargeRows.real_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem block_unsigned {a : ℕ → ℝ} {M : ℕ} {t C : ℝ} {z : ℂ}
    (ht : 0 < t) (h : ∀ i, ‖poly i z‖ ≤ C * rise i t) :
    ‖block a M z‖ ≤ C * ‖block (fun i => |a i|) M t‖ := by
  have he : block (fun i => |a i|) M t =
      ((∑ i ∈ Finset.range M, |a i| * rise i t : ℝ) : ℂ) := by
    simp [block,poly_real]
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (rise_pos ht i).le))]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_real,Real.norm_eq_abs,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem chargeRows.half_plane {d : ℕ → ℕ} (hd : chargeRows d)
    {z : ℂ} (hz : z.re < 3/4) :
    mildAt d (partialLevel d d) z := by
  obtain ⟨t,ht,ht'⟩ := exists_between (show max z.re (1/2) < 3/4 by
    exact max_lt hz (by norm_num))
  obtain ⟨hz',ht0⟩ := max_lt_iff.mp ht
  obtain ⟨b,hb,hb'⟩ := exists_between hz'
  obtain ⟨A,hA,h⟩ := hd.real_bound ht0.le ht'
  have ht1 : 0 < t := by linarith
  obtain ⟨K,hK⟩ := rect_bound ht1 hb' (show 0 < ‖z‖+1 by positivity)
  let U := {w : ℂ | w.re < b} ∩ {w : ℂ | ‖w‖ < ‖z‖+1}
  have ho : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  refine ⟨U,ho.mem_nhds ⟨hb,lt_add_one ‖z‖⟩,(1+|K|)*A,by positivity,?_⟩
  unfold held
  filter_upwards [h] with i hi w hw
  have hh (j : ℕ) : ‖poly j w‖ ≤ |K| * rise j t :=
    (hK w hw.1 hw.2 _).trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (rise_pos ht1 _).le)
  exact (block_unsigned (a := level (d i)) (M := wall d i) ht1 hh).trans
    ((mul_le_mul_of_nonneg_left hi (abs_nonneg K)).trans (absorb (abs_nonneg K) hA _))

theorem chargeRows.lifted_mild {d : ℕ → ℕ} (hd : chargeRows d)
    {z : ℂ} (hz : z.re < 3/4) : mildAt d (lifted d) z := by
  have h := (powers_mild d z).mul (hd.half_plane hz)
  have hb : ContinuousAt (fun w => -block correction 2 w) z :=
    (block_diff correction 2).continuous.continuousAt.neg
  unfold lifted
  simpa only [sub_eq_add_neg] using h.add (mildAt.fixed hb)

end NewtonGate

#print axioms NewtonGate.block_unsigned
#print axioms NewtonGate.chargeRows.half_plane
#print axioms NewtonGate.chargeRows.lifted_mild
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def softDepth : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, ∃ d N : ℕ, B^(d+1) ≤ N ∧ debt d N ≤ K^(d+1)

theorem softDepth.rows (h : softDepth) : ∃ d : ℕ → ℕ, chargeRows d := by
  obtain ⟨K,hK,h⟩ := h
  choose d N hN hp using fun i : ℕ => h (2^((i+2)^2))
  refine ⟨d,K,hK,?_⟩
  intro i
  refine le_trans (debt_mono (d i) ?_) (hp i)
  have hh := hN i
  rw [← pow_mul] at hh
  refine le_trans ?_ hh
  apply Nat.pow_le_pow_right (by decide)
  unfold width
  nlinarith [Nat.zero_le (i * d i)]

theorem no_zero_of_softDepth (h : softDepth) {z : ℂ} (hz : z.re < 3/4) :
    target z ≠ 0 := by
  obtain ⟨d,hd⟩ := h.rows
  have hg : chargeRows d := hd
  let U := {w : ℂ | w.re < 3/4}
  have ho : IsOpen U := isOpen_lt continuous_re continuous_const
  have hv : AnalyticOnNhd ℂ target U := DifferentiableOn.analyticOnNhd
    (fun _ hw => (target_diff hw).differentiableWithinAt) ho
  have hm : ((3/8:ℝ):ℂ) ∈ U := by norm_num [U]
  have hn : target ((3/8:ℝ):ℂ) ≠ 0 := by
    intro hh
    have he := target_real (by norm_num : (3/8:ℝ) < 1/2)
    rw [hh,zero_mul] at he
    exact zero_ne_one he
  exact residual_nonzero ho (convex_halfSpace_re_lt _).isPreconnected hm hv hn
    (fun i w _ => (lifted_diff d i).analyticAt w)
    (fun _ hw => hg.lifted_mild hw) (at_origin d) z hz

theorem RH_of_softDepth (h : softDepth) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs h0
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
  have hz : (1-s/2).re < 3/4 := by rw [sub_re,one_re,div_ofNat_re]; linarith
  apply no_zero_of_softDepth h hz
  rw [target,show point (1-s/2) = s by unfold point; ring,
      regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1,h0]
  simp

theorem W_of_softDepth (h : softDepth) : W := W_of_RH (RH_of_softDepth h)


def failures (N d : ℕ) :=
  (Finset.range N).filter (fun n => 1 < ticket N d n)

theorem debt_failures :
    ∃ C : ℝ, 0 < C ∧ ∀ N d, debt d N ≤ C * ((failures N d).card:ℝ) := by
  obtain ⟨C,hC,h⟩ := level_cap
  refine ⟨2*C,by positivity,?_⟩
  intro N d
  have hz (n : ℕ) (hn : n ∈ Finset.range N) (ha : n ∉ failures N d) :
      debtTerm d n * rise n (3/4) = 0 := by
    have hh : ticket N d n ≤ 1 :=
      le_of_not_gt (fun hk => ha (Finset.mem_filter.mpr ⟨hn,hk⟩))
    have hk := (ticket_iff d (mem_range.mp hn).le).mp hh
    rw [debtTerm,abs_of_nonneg hk,sub_self,zero_mul]
  unfold debt
  rw [← sum_subset (show failures N d ⊆ Finset.range N from filter_subset _ _) hz]
  calc
    _ ≤ ∑ _n ∈ failures N d, 2*C := by
      apply Finset.sum_le_sum
      intro n _
      have ht : rise n (3/4) ≤ 1 :=
        (rise_antitone (by norm_num : (0:ℝ)<3/4) (by norm_num) (Nat.zero_le n)).trans_eq
          (by simp [rise])
      refine (mul_le_of_le_one_right (debt_pos _ _) ht).trans ?_
      unfold debtTerm
      linarith [h d n, neg_le_abs (level d n)]
    _ = 2*C * ((failures N d).card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]

def sparseDepth : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ, ∃ d N : ℕ, B^(d+1) ≤ N ∧ (failures N d).card ≤ K^(d+1)

theorem sparseDepth.soft (h : sparseDepth) : softDepth := by
  obtain ⟨K,hK,h⟩ := h
  have hp : (0:ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨C,hC,hf⟩ := debt_failures
  refine ⟨(1+C)*K,by positivity,?_⟩
  intro B
  obtain ⟨d,N,hN,hd⟩ := h B
  refine ⟨d,N,hN,(hf N d).trans (le_trans ?_ (absorb hC.le hp _))⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hC.le

theorem RH_of_sparseDepth (h : sparseDepth) : RiemannHypothesis :=
  RH_of_softDepth h.soft

theorem W_of_sparseDepth (h : sparseDepth) : W := W_of_softDepth h.soft

#check softDepth
#check RH_of_softDepth
#check RH_of_sparseDepth
#check W_of_sparseDepth

end NewtonGate

#print axioms NewtonGate.softDepth.rows
#print axioms NewtonGate.no_zero_of_softDepth
#print axioms NewtonGate.RH_of_softDepth
#print axioms NewtonGate.W_of_softDepth
#print axioms NewtonGate.debt_failures
#print axioms NewtonGate.sparseDepth.soft
#print axioms NewtonGate.RH_of_sparseDepth
#print axioms NewtonGate.W_of_sparseDepth
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem debtTerm_step (d n : ℕ) :
    debtTerm (d+1) n ≤ cesaro (debtTerm d) n := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  simp only [debtTerm,level,cesaro,prefixA,abs_div,abs_of_pos hn,
    Finset.sum_sub_distrib,← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_sub (Finset.abs_sum_le_sum_abs _ _) le_rfl) hn.le

theorem debt_step (d N : ℕ) : debt (d+1) N ≤ 4 * debt d N := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, cesaro (debtTerm d) n * rise n (3/4) :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (debtTerm_step d n)
        (rise_pos (by norm_num) _).le
    _ ≤ _ := by
      have h := cesaro_finite (debtTerm d) (3/4) N
      have hp : 0 ≤ prefixA (debtTerm d) N := sum_nonneg fun n _ => debt_pos _ _
      unfold debt
      linarith [mul_nonneg hp (rise_pos (by norm_num : (0:ℝ) < 3/4) N).le]

theorem debt_nonneg (d N : ℕ) : 0 ≤ debt d N :=
  sum_nonneg fun _ _ => mul_nonneg (debt_pos _ _) (rise_pos (by norm_num) _).le

theorem debt_pad {d k : ℕ} (h : d ≤ k) (N : ℕ) : debt k N ≤ 4^k * debt d N := by
  induction k, h using Nat.le_induction with
  | base => exact le_mul_of_one_le_left (debt_nonneg _ _) (one_le_pow₀ (by norm_num))
  | succ k _ ih =>
    rw [pow_succ',mul_assoc]
    exact (debt_step k N).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

def subpower : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∃ d k N : ℕ, d ≤ k ∧ B^(k+1) ≤ N ∧ debt d N ≤ C^(k+1)

theorem subpower.soft (h : subpower) : softDepth := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨4*C,by positivity,?_⟩
  intro B
  obtain ⟨d,k,N,hd,hN,hp⟩ := h B
  refine ⟨k,N,hN,(debt_pad hd N).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ k)) hp
    (debt_nonneg _ _) (by positivity)

theorem RH_of_subpower (h : subpower) : RiemannHypothesis := RH_of_softDepth h.soft

theorem W_of_subpower (h : subpower) : W := W_of_softDepth h.soft

end NewtonGate

#print axioms NewtonGate.debtTerm_step
#print axioms NewtonGate.debt_step
#print axioms NewtonGate.debt_nonneg
#print axioms NewtonGate.debt_pad
#print axioms NewtonGate.subpower.soft
#print axioms NewtonGate.RH_of_subpower
#print axioms NewtonGate.W_of_subpower
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem level_half :
    ∃ C : ℝ, 0 < C ∧ ∀ d n, |level d n| ≤ C * 2^d * half n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (price_small 1 zero_lt_one)
  let C := 1 + ∑ n ∈ Finset.range N, |level 0 n| / half n
  have hc : 1 ≤ C := le_add_of_nonneg_right <|
    sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (half_pos i).le
  refine ⟨C,by linarith,?_⟩
  intro d
  induction d with
  | zero =>
    intro n
    rw [pow_zero,mul_one]
    rcases lt_or_ge n N with hn | hn
    · rw [← div_le_iff₀ (half_pos n)]
      exact (single_le_sum (f := fun i => |level 0 i| / half i)
        (fun i _ => div_nonneg (abs_nonneg _) (half_pos i).le)
        (mem_range.mpr hn)).trans (le_add_of_nonneg_left zero_le_one)
    simpa only [level,abs_neg] using (hN _ hn).trans
      (mul_le_mul_of_nonneg_right hc (half_pos n).le)
  | succ d ih =>
    intro n
    have hp := half_pos n
    have hC : 0 < C := by linarith
    rw [level,cesaro,prefixA,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
      div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), C * 2^d * half j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ih j)
      _ = C * 2^d * ((2*(n:ℝ)+1)*half n) := by rw [← Finset.mul_sum,half_sum]
      _ ≤ _ := by
        rw [pow_succ]
        linarith [show 0 < C*2^d*half n by positivity]

def toll (n : ℕ) : ℚ :=
  Ring.multichoose (1/2:ℚ) n * Ring.multichoose (3/4:ℚ) n

def fine (N d : ℕ) := ∑ n ∈ failures N d, toll n

theorem rat_rise (n : ℕ) (q : ℚ) : ((Ring.multichoose q n : ℚ) : ℝ) = rise n q := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [step,rise_step]
    push_cast
    rw [ih]

theorem toll_cast (n : ℕ) : (toll n:ℝ) = half n * rise n (3/4) := by
  rw [toll,Rat.cast_mul,rat_rise,rat_rise]
  norm_num [half]

end NewtonGate

#print axioms NewtonGate.level_half
#print axioms NewtonGate.rat_rise
#print axioms NewtonGate.toll_cast
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem debt_fine :
    ∃ C : ℝ, 0 < C ∧ ∀ N d, debt d N ≤ C * 2^d * (fine N d:ℝ) := by
  obtain ⟨C,hC,h⟩ := level_half
  refine ⟨2*C,by positivity,?_⟩
  intro N d
  have hz (n : ℕ) (hn : n ∈ Finset.range N) (ha : n ∉ failures N d) :
      debtTerm d n * rise n (3/4) = 0 := by
    have hh : ticket N d n ≤ 1 :=
      le_of_not_gt (fun hk => ha (Finset.mem_filter.mpr ⟨hn,hk⟩))
    have hk := (ticket_iff d (mem_range.mp hn).le).mp hh
    rw [debtTerm,abs_of_nonneg hk,sub_self,zero_mul]
  unfold debt fine
  rw [← sum_subset (show failures N d ⊆ Finset.range N from filter_subset _ _) hz,
    Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [toll_cast,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rise_pos (by norm_num) _).le
  unfold debtTerm
  linarith [h d n, neg_le_abs (level d n)]

def cheap : Prop :=
  ∀ B : ℕ, ∃ d k N : ℕ, d ≤ k ∧ B^(k+1) ≤ N ∧ fine N d ≤ 2^(k+1)

theorem cheap.sub (h : cheap) : subpower := by
  obtain ⟨C,hC,hf⟩ := debt_fine
  refine ⟨(1+C)*4,by positivity,?_⟩
  intro B
  obtain ⟨d,k,N,hd,hN,hp⟩ := h B
  refine ⟨d,k,N,hd,hN,(hf N d).trans ?_⟩
  have hh : (fine N d:ℝ) ≤ 2^(k+1) := by exact_mod_cast hp
  calc
    _ ≤ C * 2^d * 2^(k+1) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ C * 2^(k+1) * 2^(k+1) := by
      have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hd.trans (Nat.le_succ k))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) (by positivity)
    _ = C * 4^(k+1) := by rw [mul_assoc,← mul_pow]; norm_num
    _ ≤ _ := absorb hC.le (by norm_num) _

theorem RH_of_cheap (h : cheap) : RiemannHypothesis := RH_of_subpower h.sub

theorem W_of_cheap (h : cheap) : W := W_of_subpower h.sub

theorem RH_of_rational_cost (h : ∀ B : ℕ, ∃ d k N : ℕ, d ≤ k ∧ B^(k+1) ≤ N ∧
    (∑ n ∈ (Finset.range N).filter (fun n => 1 < ticket N d n),
      Ring.multichoose (1/2:ℚ) n * Ring.multichoose (3/4:ℚ) n) ≤ 2^(k+1)) :
    RiemannHypothesis := RH_of_cheap h

#check RH_of_rational_cost
#check W_of_cheap

end NewtonGate

#print axioms NewtonGate.debt_fine
#print axioms NewtonGate.cheap.sub
#print axioms NewtonGate.RH_of_cheap
#print axioms NewtonGate.W_of_cheap
#print axioms NewtonGate.RH_of_rational_cost
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def chance (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => rise n (1+a)

theorem chance_step {a : ℝ} (n : ℕ) :
    chance a (n+2) = (1+a/((n:ℝ)+1)) * chance a (n+1) := by
  rw [chance,chance,rise_step]
  field_simp
  ring

theorem chance_large {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 1 ≤ chance a (n+1) := by
  induction n with
  | zero => simp [chance,rise]
  | succ n ih =>
    rw [chance_step]
    exact ih.trans (le_mul_of_one_le_left (by linarith)
      (le_add_of_nonneg_right (by positivity)))

theorem chance_sum (a : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), chance a j) * (1+a) = ((n:ℝ)+a)*chance a n := by
  induction n with
  | zero => simp [chance]
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1),add_mul,ih,Nat.cast_succ]
    rcases n with _|n
    · simp [chance,rise]
    rw [chance_step,Nat.cast_succ]
    field_simp
    ring

theorem chance_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ chance a n := by
  rcases n with _|n
  · rw [chance]
  exact zero_le_one.trans (chance_large ha n)

theorem chance_cesaro {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (n : ℕ) :
    cesaro (chance a) n ≤ chance a n / (1+a) := by
  have hh := chance_nonneg ha n
  rw [cesaro,prefixA,div_le_div_iff₀ (by positivity) (by positivity),chance_sum,mul_comm (chance a n)]
  exact mul_le_mul_of_nonneg_right (by linarith) hh

theorem level_start (n : ℕ) : -511 ≤ level 0 n := by
  by_cases hn : 2 ≤ n
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hl : (1/2:ℝ) ≤ Real.log n :=
      le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
        (Real.log_le_log (by norm_num) hn')
    have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
    have hd : 1/2 ≤ Real.sqrt n * Real.log n := by nlinarith
    have h4 := (le_abs_self _).trans (price_bound hn)
    have hu := h4.trans (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num : (0:ℝ) < 1/2) hd)
    rw [level]
    linarith
  have hh : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  linarith [base_level_bound n]

theorem survival {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (d n : ℕ) :
    1 - 512 * chance a n / (1+a)^d ≤ level d n := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero,div_one]
    rcases n with _|n
    · simpa [chance] using base_level_bound 0
    linarith [level_start (n+1),chance_large ha n]
  | succ d ih =>
    rw [level,cesaro,prefixA]
    calc
      _ ≤ 1 - 512 * cesaro (chance a) n / (1+a)^d := by
        rw [pow_succ,← div_div,div_right_comm]
        refine sub_le_sub le_rfl ?_
        rw [mul_div_assoc 512 (chance a n) (1+a)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (chance_cesaro ha hu n) (by norm_num))
          (by positivity)
      _ = (∑ j ∈ Finset.range (n+1), (1-512*chance a j/(1+a)^d))/((n:ℝ)+1) := by
        rw [cesaro,prefixA,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
          nsmul_eq_mul,Nat.cast_succ,← Finset.sum_div,← Finset.mul_sum]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ih j) (by positivity)

end NewtonGate

#print axioms NewtonGate.chance_step
#print axioms NewtonGate.chance_large
#print axioms NewtonGate.chance_sum
#print axioms NewtonGate.chance_nonneg
#print axioms NewtonGate.chance_cesaro
#print axioms NewtonGate.level_start
#print axioms NewtonGate.survival
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem log_step_down {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
  rw [Real.log_div hx.ne' (by positivity)] at h
  have hh : 1/(x+1) + x/(x+1) = 1 := by rw [← add_div,add_comm,div_self (by positivity)]
  linarith

theorem chance_log {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.log (chance a (n+1)) ≤ a*(1 + Real.log n) := by
  induction n with
  | zero => simp [chance,rise,ha]
  | succ n ih =>
    have hc : 0 < chance a (n+1) := zero_lt_one.trans_le (chance_large ha n)
    rw [chance_step, Real.log_mul (by positivity) hc.ne']
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a/((n:ℝ)+1))
    rcases n with _|n
    · norm_num [chance,rise] at hu ⊢
      linarith
    have hp : 0 < ((n.succ:ℕ):ℝ) := by positivity
    have ht := mul_le_mul_of_nonneg_left (log_step_down hp) ha
    rw [mul_one_div] at ht
    rw [Nat.cast_succ (n.succ)]
    linarith

end NewtonGate

#print axioms NewtonGate.log_step_down
#print axioms NewtonGate.chance_log
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem chance_pass {N d : ℕ} {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hd : 9 + a*(1+Real.log ((N:ℝ)+1)) ≤ (d:ℝ)*Real.log (1+a)) :
    passes N d := by
  rw [passes_iff]
  intro n hn
  apply le_trans _ (survival ha hu d n)
  refine sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < (1+a)^d)).mpr ?_)
  rcases n with _|n
  · rw [chance,mul_zero]
    positivity
  have hc := zero_lt_one.trans_le (chance_large ha n)
  rw [← Real.log_le_log_iff (by positivity : (0:ℝ) < 512*chance a (n+1))
    (by positivity : (0:ℝ) < (1+a)^d),Real.log_mul (by norm_num) hc.ne',Real.log_pow]
  have hh : Real.log (512:ℝ) ≤ 9 := by
    rw [show (512:ℝ)=2^9 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : Real.log n ≤ Real.log ((N:ℝ)+1) := by
    by_cases hz : n = 0
    · rw [hz,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by simp)
    apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
    exact le_trans (Nat.cast_le.mpr (show n ≤ N by omega)) (by linarith)
  linarith [chance_log ha n,mul_le_mul_of_nonneg_left hs ha]

theorem logistic {L : ℝ} (hL : 0 < L) : 1/(L+1) ≤ Real.log (1+1/L) := by
  have h := log_step_down hL
  rw [← Real.log_div (by positivity) hL.ne',add_div,div_self hL.ne'] at h
  exact h

theorem log_pass {N d : ℕ}
    (hd : Real.log ((N:ℝ)+1) + 10 * Real.sqrt (1+Real.log ((N:ℝ)+1)) + 10 ≤ d) :
    passes N d := by
  let L := Real.sqrt (1+Real.log ((N:ℝ)+1))
  have hp : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by simp)
  have hL : 1 ≤ L := Real.one_le_sqrt.mpr (by linarith)
  have hl : 0 < L := by linarith
  have hsq : L^2 = 1+Real.log ((N:ℝ)+1) := Real.sq_sqrt (by linarith)
  refine chance_pass (a:=1/L) (by positivity)
    ((div_le_one hl).mpr hL) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logistic hl) (Nat.cast_nonneg d))
  rw [← hsq,show 1/L*L^2 = L by field_simp,mul_one_div,le_div_iff₀ (by positivity : 0 < L+1)]
  change Real.log ((N:ℝ)+1) + 10 * L + 10 ≤ d at hd
  nlinarith

#check survival
#check log_pass

end NewtonGate

#print axioms NewtonGate.chance_pass
#print axioms NewtonGate.logistic
#print axioms NewtonGate.log_pass
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def chip (a : ℝ) (j k : ℕ) : ℝ := if j ≤ k then a/((k:ℝ)+1) else 0

def tally (a : ℝ) (j : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | d+1 => fun N => ∑ k ∈ Finset.range N, chip a j k * tally a j d (k+1)

def seriesRow (a : ℝ) (j N d : ℕ) := tally a j d N

def adds (x : ℝ) (f g : ℕ → ℝ) : Prop :=
  g 0 = f 0 ∧ ∀ d, g (d+1) = f (d+1) + x * g d

theorem series_add (a : ℝ) (j N : ℕ) :
    adds (chip a j N) (seriesRow a j N) (seriesRow a j (N+1)) := by
  refine ⟨rfl,fun d => ?_⟩
  simp only [seriesRow,tally,Finset.sum_range_succ _ N]

theorem chip_bounds {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) (j k : ℕ) :
    0 ≤ chip a j k ∧ chip a j k < 1 := by
  unfold chip
  split
  · exact ⟨by positivity,(div_lt_one (by positivity : 0 < (k:ℝ)+1)).mpr (by linarith)⟩
  exact ⟨le_rfl,zero_lt_one⟩

theorem tally_nonneg {a : ℝ} (ha : 0 ≤ a) (j d N : ℕ) : 0 ≤ tally a j d N := by
  induction d generalizing N with
  | zero => rw [tally]; exact zero_le_one
  | succ d ih =>
    rw [tally]
    apply sum_nonneg
    intro k _
    exact mul_nonneg (by unfold chip; split <;> positivity) (ih (k+1))

theorem tally_empty (a : ℝ) {N j : ℕ} (h : N ≤ j) (d : ℕ) :
    tally a j (d+1) N = 0 := by
  rw [tally]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hh := (mem_range.mp hk).trans_le h
  simp [chip,not_le.mpr hh]

theorem adds.square {x y : ℝ} {f g F G : ℕ → ℝ}
    (h : adds x f g) (u : adds y f F) (v : adds y g G) : adds x F G := by
  have he : G 0 = F 0 := v.1.trans (h.1.trans u.1.symm)
  refine ⟨he,?_⟩
  intro d
  induction d with
  | zero =>
    rw [v.2,u.2,h.2,v.1,h.1,u.1]
    ring
  | succ d ih =>
    rw [v.2 (d+1),u.2 (d+1),h.2 (d+1),
        show g (d+1) = G (d+1) - y * G d by linarith [v.2 d],ih]
    ring

theorem series_remove (a : ℝ) {j N : ℕ} (hj : j < N) :
    adds (a/((j:ℝ)+1)) (seriesRow a (j+1) N) (seriesRow a j N) := by
  induction N, hj using Nat.le_induction with
  | base =>
    refine ⟨rfl,fun d => ?_⟩
    rw [(series_add a j j).2]
    simp only [seriesRow,chip,if_pos le_rfl,tally_empty a le_rfl,zero_add]
  | succ N h ih =>
    have hh := series_add a (j+1) N
    rw [show chip a (j+1) N = chip a j N by
      simp [chip,h,le_trans (Nat.le_succ _) h]] at hh
    exact ih.square hh (series_add a j N)

end NewtonGate

#print axioms NewtonGate.series_add
#print axioms NewtonGate.chip_bounds
#print axioms NewtonGate.tally_nonneg
#print axioms NewtonGate.tally_empty
#print axioms NewtonGate.adds.square
#print axioms NewtonGate.series_remove
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def lag (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => x * (f d + lag x f d)

theorem adds.lag_add {y : ℝ} {f g : ℕ → ℝ} (h : adds y f g) (x : ℝ) (d : ℕ) :
    lag x g (d+1) = lag x f (d+1) + y * lag x g d := by
  induction d with
  | zero => simp only [lag,h.1,mul_zero,add_zero]
  | succ d ih =>
    rw [lag,h.2]
    conv_rhs => lhs; rw [lag]
    rw [ih]
    have hh : lag x f (d+1) = x * (g d + lag x g d) - y * lag x g d := by
      rw [lag] at ih
      linarith
    rw [hh]
    ring

theorem adds.count {y : ℝ} {f g : ℕ → ℝ} (h : adds y f g) (d : ℕ) :
    ((d:ℝ)+1) * g (d+1) =
      ((d:ℝ)+1) * f (d+1) + y * ((d:ℝ) * g d - lag y g d) + lag y g (d+1) := by
  rw [h.2,lag]
  ring

theorem tally_count (a : ℝ) (j N d : ℕ) :
    (d:ℝ) * seriesRow a j N d =
      ∑ k ∈ Finset.range N, lag (chip a j k) (seriesRow a j N) d := by
  induction N generalizing d with
  | zero =>
    rcases d with _|d
    · simp
    simp [seriesRow,tally_empty a (Nat.zero_le _)]
  | succ N ih =>
    induction d with
    | zero => simp [lag]
    | succ d hd =>
      have ht := series_add a j N
      rw [Nat.cast_succ, ht.count,show ((d:ℝ)+1) * seriesRow a j N (d+1) =
         ∑ k ∈ Finset.range N, lag (chip a j k) (seriesRow a j N) (d+1) by
           simpa only [Nat.cast_succ] using ih (d+1),hd,Finset.sum_range_succ _ N,
           add_sub_cancel_right,Finset.sum_range_succ _ N]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k _ => (ht.lag_add _ d).symm

theorem lag_le {x A : ℝ} {f : ℕ → ℝ} (hx : 0 ≤ x) (hu : x < 1) (hA : 0 ≤ A)
    (d : ℕ) (h : ∀ k < d, f k ≤ A) : lag x f d ≤ x / (1-x) * A := by
  induction d with
  | zero =>
    rw [lag]
    exact mul_nonneg (div_nonneg hx (by linarith)) hA
  | succ d ih =>
    rw [lag]
    calc
      _ ≤ x * (A + x/(1-x)*A) :=
        mul_le_mul_of_nonneg_left (add_le_add (h _ (Nat.lt_succ_self _))
          (ih fun k hk => h _ (Nat.lt_succ_of_lt hk))) hx
      _ = _ := by
        have hn : 1-x ≠ 0 := by linarith
        field_simp
        ring

end NewtonGate

#print axioms NewtonGate.adds.lag_add
#print axioms NewtonGate.adds.count
#print axioms NewtonGate.tally_count
#print axioms NewtonGate.lag_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def fades (f : ℕ → ℝ) : Prop :=
  ∀ d, f (d+1) ≤ f d → f (d+2) ≤ f (d+1)

theorem adds.early {y : ℝ} {f g : ℕ → ℝ} (h : adds y f g) (hy : 0 ≤ y)
    (hf : fades f) (h0 : 0 ≤ g 0) (d : ℕ) (hd : g (d+1) ≤ g d) :
    f (d+1) ≤ f d := by
  induction d with
  | zero =>
    have hh := h.2 0
    linarith [h.1,mul_nonneg hy h0]
  | succ d ih =>
    rcases le_total (g (d+1)) (g d) with h1|h1
    · exact hf d (ih h1)
    linarith [h.2 d,h.2 (d+1),mul_le_mul_of_nonneg_left h1 hy]

theorem series_fades {a : ℝ} (ha : 0 ≤ a) (j N : ℕ) : fades (seriesRow a j N) := by
  induction N with
  | zero =>
    intro d _
    simp only [seriesRow,tally_empty a (Nat.zero_le _),le_refl]
  | succ N ih =>
    have h := series_add a j N
    have hx : 0 ≤ chip a j N := by unfold chip; split <;> positivity
    have hz : 0 ≤ seriesRow a j (N+1) 0 := zero_le_one
    intro d hd
    rw [h.2 (d+1)]
    exact (add_le_add (ih d (h.early hx ih hz d hd))
      (mul_le_mul_of_nonneg_left hd hx)).trans_eq (h.2 d).symm

theorem fades.record {f : ℕ → ℝ} (h : fades f) {d : ℕ} (hd : f d < f (d+1)) :
    ∀ j < d+1, f j ≤ f d := by
  induction d with
  | zero =>
    intro j hj
    rw [show j = 0 by omega]
  | succ d ih =>
    have he : f d < f (d+1) := lt_of_not_ge fun h1 => hd.not_ge (h _ h1)
    intro j hj
    by_cases h1 : j = d+1
    · exact le_of_eq (congrArg f h1)
    exact (ih he j (by omega)).trans he.le

def bill (a : ℝ) (j N : ℕ) :=
  ∑ k ∈ Finset.range N, chip a j k / (1-chip a j k)

theorem tally_drop {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) {j N d : ℕ}
    (hd : bill a j N ≤ (d:ℝ)+1) :
    seriesRow a j N (d+1) ≤ seriesRow a j N d := by
  by_contra! hh
  have hm := (series_fades ha j N).record hh
  have hz : 0 ≤ seriesRow a j N d := tally_nonneg ha _ _ _
  have hx : (↑(d+1:ℕ):ℝ) * seriesRow a j N (d+1) ≤ bill a j N * seriesRow a j N d := by
    rw [tally_count,bill,Finset.sum_mul]
    exact sum_le_sum fun k _ => lag_le (chip_bounds ha hu j k).1
      (chip_bounds ha hu j k).2 hz _ hm
  rw [Nat.cast_succ] at hx
  exact (mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ) < d+1)).not_ge
    (hx.trans (mul_le_mul_of_nonneg_right hd hz))

end NewtonGate

#print axioms NewtonGate.adds.early
#print axioms NewtonGate.series_fades
#print axioms NewtonGate.fades.record
#print axioms NewtonGate.tally_drop
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem bill_le {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) (j N : ℕ) :
    bill a j N ≤ bill a 0 N := by
  apply sum_le_sum
  intro k _
  rcases le_or_gt j k with hh|hh
  · simp [chip,hh]
  have h := chip_bounds ha hu 0 k
  rw [show chip a j k = 0 by simp [chip,hh],zero_div]
  exact div_nonneg h.1 (by linarith [h.2])

theorem tally_chain {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) {d N j : ℕ}
    (hd : bill a 0 N ≤ (d:ℝ)+1) (hj : j < N) :
    seriesRow a (j+1) N (d+1) ≤
        (1-a/((j:ℝ)+1)) * seriesRow a j N (d+1) := by
  have hm := tally_drop ha hu ((bill_le ha hu j N).trans hd)
  have hh := (series_remove a hj).2 d
  linarith [mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ a/((j:ℝ)+1))]

theorem tally_compare {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) {d N j : ℕ}
    (hd : bill a 0 N ≤ (d:ℝ)+1) (hj : j ≤ N) :
    seriesRow a j N (d+1) ≤ rise j (1-a) * seriesRow a 0 N (d+1) := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    refine (tally_chain ha hu hd hj).trans ?_
    have hm := ih (by omega)
    have hp : 0 ≤ 1-a/((j:ℝ)+1) := sub_nonneg.mpr
      ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith))
    have hr : rise (j+1) (1-a) = (1-a/((j:ℝ)+1))*rise j (1-a) := by
      rw [rise_step]
      field_simp
      ring
    rw [hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hp

end NewtonGate

#print axioms NewtonGate.bill_le
#print axioms NewtonGate.tally_chain
#print axioms NewtonGate.tally_compare
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem tally_collect (a : ℝ) (n d k : ℕ) (hk : k ∈ Finset.range (n+1)) :
    (∑ j ∈ Finset.range (n+1), level 0 j * (chip a j k * tally a j d (k+1))) =
      a/((k:ℝ)+1) * ∑ j ∈ Finset.range (k+1), level 0 j * tally a j d (k+1) := by
  have hsub : Finset.range (k+1) ⊆ Finset.range (n+1) :=
    Finset.range_mono (mem_range.mp hk)
  rw [← sum_subset hsub (f:=fun j => level 0 j * (chip a j k * tally a j d (k+1))) ?_,
      Finset.mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [chip,if_pos h,mul_left_comm]
  intro j _ hj
  have hh : ¬j ≤ k := fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h))
  rw [chip,if_neg hh,zero_mul,mul_zero]

theorem tally_level (a : ℝ) (n d : ℕ) :
    (∑ j ∈ Finset.range (n+1), level 0 j * tally a j d (n+1)) =
           a^d * ((n:ℝ)+1) * level (d+1) n := by
  induction d generalizing n with
  | zero =>
    simp only [tally,mul_one,pow_zero,one_mul,level,cesaro,prefixA]
    field_simp
  | succ d ih =>
    simp only [tally,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ Finset.range (n+1), a^(d+1)*level (d+1) k := by
        refine sum_congr rfl fun k hk => ?_
        rw [tally_collect _ _ _ _ hk,ih,pow_succ]
        field_simp
      _ = _ := by
        rw [← Finset.mul_sum,show level (d+2) n = cesaro (level (d+1)) n by rfl,cesaro,prefixA]
        field_simp

theorem tally_zero (a : ℝ) (n d : ℕ) :
    (∑ j ∈ Finset.range (n+1), level 0 j * seriesRow a j (n+1) d) =
        a^d * ((n:ℝ)+1) * level (d+1) n := tally_level a n d

end NewtonGate

#print axioms NewtonGate.tally_collect
#print axioms NewtonGate.tally_level
#print axioms NewtonGate.tally_zero
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem bill_item {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) {k : ℕ} (hk : 0 < k) :
    chip a 0 k / (1-chip a 0 k) ≤ a/(k:ℝ) := by
  have hq := (chip_bounds ha hu 0 k).2
  rw [div_le_div_iff₀ (sub_pos.mpr hq) (Nat.cast_pos.mpr hk),chip,if_pos (Nat.zero_le k)]
  have hh := mul_nonneg ha (sub_nonneg.mpr hu.le)
  field_simp
  nlinarith

theorem bill_log {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) (n : ℕ) :
    bill a 0 (n+1) ≤ a/(1-a) + a*(1+Real.log n) := by
  induction n with
  | zero =>
    simpa [bill,chip] using (le_add_of_nonneg_right ha : a/(1-a) ≤ a/(1-a)+a)
  | succ n ih =>
    rw [bill,Finset.sum_range_succ _ (n+1)]
    have ht := bill_item ha hu (Nat.succ_pos n)
    rw [Nat.cast_succ] at ht ⊢
    change bill a 0 (n+1) + _ ≤ _
    rcases n with _|n
    · norm_num [bill,chip] at ht ⊢
      linarith
    have hr := mul_le_mul_of_nonneg_left (log_step_down
      (Nat.cast_pos.mpr (Nat.succ_pos n) : (0:ℝ) < n.succ)) ha
    rw [mul_one_div] at hr
    linarith

theorem bill_bound {a : ℝ} (ha : 0 ≤ a) (hu : a < 1)
    {n N : ℕ} (hn : n ≤ N) :
    bill a 0 (n+1) ≤ a/(1-a)+a+a*Real.log ((N:ℝ)+1) := by
  have ht : Real.log n ≤ Real.log ((N:ℝ)+1) := by
    by_cases hz : n = 0
    · rw [hz,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by simp)
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
      ((Nat.cast_le.mpr hn).trans (by linarith))
  linarith [bill_log ha hu n,mul_le_mul_of_nonneg_left ht ha]

end NewtonGate

#print axioms NewtonGate.bill_item
#print axioms NewtonGate.bill_log
#print axioms NewtonGate.bill_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem lower_half {n : ℕ} (hn : 1 ≤ n) : -level 0 n ≤ 960 * half n := by
  rcases eq_or_lt_of_le hn with he|he
  · subst n
    have h := base_level_bound 1
    norm_num [half,rise] at h ⊢
    linarith
  have h2 : 2 ≤ n := he
  have hh : (2:ℝ) ≤ n := by exact_mod_cast h2
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hl : (1/2:ℝ) ≤ Real.log n :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hh)
  have hb := (le_abs_self _).trans (price_bound h2)
  rw [level,neg_neg]
  refine hb.trans ?_
  rw [div_le_iff₀ (mul_pos hs (by linarith : 0 < Real.log n))]
  linarith [mul_le_mul (half_sqrt hn) hl (by norm_num) (by have := half_pos n; positivity)]

def pairMass (t : ℝ) (n : ℕ) := half n * rise n t

theorem pair_nonneg {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 ≤ pairMass t n :=
  mul_nonneg (half_pos n).le (rise_pos ht n).le

theorem pair_step {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) :
    (1/2-t) * pairMass t n ≤ ((n:ℝ)+1)*pairMass t n -
        ((n:ℝ)+2)*pairMass t (n+1) := by
  have hh : (1/2-t) ≤ ((n:ℝ)+1) -
      ((n:ℝ)+2)*((n:ℝ)+1/2)*((n:ℝ)+t)/((n:ℝ)+1)^2 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  refine (mul_le_mul_of_nonneg_right hh (pair_nonneg ht n)).trans_eq ?_
  rw [sub_mul]
  unfold pairMass
  rw [half_step,rise_step n t]
  field_simp

theorem pair_total {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (N : ℕ) :
    (1/2-t) * (∑ j ∈ Finset.range (N+1), pairMass t j)
          + ((N:ℝ)+2)*pairMass t (N+1) ≤ 1/2 := by
  induction N with
  | zero =>
    norm_num [pairMass,half,rise]
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N+1),mul_add,Nat.cast_succ]
    have h := pair_step ht hu (N+1)
    rw [Nat.cast_succ] at h
    linarith

end NewtonGate

#print axioms NewtonGate.lower_half
#print axioms NewtonGate.pair_nonneg
#print axioms NewtonGate.pair_step
#print axioms NewtonGate.pair_total
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def testSlope : ℝ := 1999/2000

theorem slope_range : 0 < testSlope ∧ testSlope < 1 := by norm_num [testSlope]

theorem pair_compensate (n : ℕ) :
    960 * (∑ j ∈ Finset.range (n+1), pairMass (1-testSlope) j) ≤ 961 := by
  have ht : 0 < 1-testSlope := by norm_num [testSlope]
  have h := pair_total ht (by norm_num [testSlope]) n
  have hh : 0 ≤ ((n:ℝ)+2) * pairMass (1-testSlope) (n+1) :=
    mul_nonneg (by positivity) (pair_nonneg ht _)
  unfold testSlope at *
  linarith

theorem tally_item {n d : ℕ} (hd : bill testSlope 0 (n+1) ≤ (d:ℝ)+1)
    (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
    ((if j = 0 then (961:ℝ) else 0)-960*pairMass (1-testSlope) j)
       * seriesRow testSlope 0 (n+1) (d+1) ≤
          level 0 j * seriesRow testSlope j (n+1) (d+1) := by
  have h0 : 0 ≤ seriesRow testSlope 0 (n+1) (d+1) := tally_nonneg slope_range.1.le _ _ _
  by_cases hz : j = 0
  · subst j
    have hb := base_level_bound 0
    refine mul_le_mul_of_nonneg_right ?_ h0
    norm_num [pairMass,half,rise] at hb ⊢
    linarith
  rw [if_neg hz,zero_sub,pairMass]
  have hi : 0 ≤ seriesRow testSlope j (n+1) (d+1) := tally_nonneg slope_range.1.le _ _ _
  have hc := tally_compare slope_range.1.le slope_range.2 hd (mem_range.mp hj).le
  have hp := half_pos j
  linarith [mul_le_mul_of_nonneg_right (lower_half (Nat.pos_of_ne_zero hz)) hi,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 960 * half j)]

theorem tally_positive {n d : ℕ} (hd : bill testSlope 0 (n+1) ≤ (d:ℝ)+1) :
    0 ≤ level (d+2) n := by
  have h := sum_le_sum (tally_item hd)
  rw [tally_zero,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  have he : (∑ j ∈ Finset.range (n+1), if j = 0 then (961:ℝ) else 0) = 961 := by simp
  rw [he] at h
  have hp := slope_range.1
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr (pair_compensate n))
    (tally_nonneg hp.le 0 (d+1) (n+1))).trans h) (by positivity)

theorem better_pass {N d : ℕ}
    (h : (1999/2000:ℝ) * Real.log ((N:ℝ)+1) + 2001 ≤ d) :
    passes N d := by
  have hp := Real.log_nonneg (show 1 ≤ (N:ℝ)+1 by simp)
  have hd : (2:ℝ) ≤ d := by linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by exact_mod_cast hd)
  rw [Nat.add_comm 2] at h ⊢
  push_cast at h
  rw [passes_iff]
  intro n hn
  apply tally_positive
  refine (bill_bound slope_range.1.le slope_range.2 hn).trans ?_
  unfold testSlope
  norm_num
  linarith

#check better_pass

end NewtonGate

#print axioms NewtonGate.slope_range
#print axioms NewtonGate.pair_compensate
#print axioms NewtonGate.tally_item
#print axioms NewtonGate.tally_positive
#print axioms NewtonGate.better_pass
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def rail (a : ℕ → ℝ) (t : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, a n * rise n t

def fence (a : ℕ → ℝ) (t K : ℝ) (n : ℕ) :=
  (K + rail a t (n+1))/(((n:ℝ)+t) * rise n t)

def fracR (x t : ℝ) (n : ℕ) := rise n x / rise n t

theorem rail_step (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    rail a t (n+1) = rail a t n + a n * rise n t := Finset.sum_range_succ _ _

theorem fracR_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (n : ℕ) :
    0 < fracR x t n := div_pos (rise_pos hx _) (rise_pos ht _)

theorem fracR_step {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (n : ℕ) :
    fracR x t (n+1) = (1 - (t-x)/((n:ℝ)+t)) * fracR x t n := by
  unfold fracR
  have h := rise_ratio hx ht n
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem fracR_anti {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    Antitone (fracR x t) := by
  apply antitone_nat_of_succ_le
  intro n
  have ht := hx.trans hxt
  rw [fracR_step hx ht]
  have hr := sub_pos.mpr hxt
  exact mul_le_of_le_one_left (fracR_pos hx ht n).le (sub_le_self _ (by positivity))

theorem fracR_major {x t : ℝ} (hx : 0 < x) (hxt : x < t) (ht : t ≤ 1) (n : ℕ) :
    fracR x t n ≤ rise n (1-(t-x)) := by
  have hp := hx.trans hxt
  have hr := sub_pos.mpr hxt
  induction n with
  | zero => simp [fracR,rise]
  | succ n ih =>
    have he : rise (n+1) (1-(t-x)) =
        (1 - (t-x)/((n:ℝ)+1))*rise n (1-(t-x)) := by
      rw [rise_step]
      field_simp
      ring
    rw [fracR_step hx hp,he]
    refine mul_le_mul ?_ ih (fracR_pos hx hp _).le ?_
    · exact sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)) _
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith))

theorem fracR_limit {x t : ℝ} (hx : 0 < x) (hxt : x < t) (ht : t ≤ 1) :
    Tendsto (fracR x t) atTop (𝓝 0) :=
  squeeze_zero (fun n => (fracR_pos hx (hx.trans hxt) n).le)
    (fracR_major hx hxt ht) (rise_vanish (by linarith) (by linarith))

theorem fence_finite (a : ℕ → ℝ) (K : ℝ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (N : ℕ) :
    rail (fence a t K) x N * (t-x) =
      K + rail a x N - (K + rail a t N) * fracR x t N := by
  induction N with
  | zero => simp [rail,fracR,rise]
  | succ n ih =>
    have h0 := rise_pos ht n
    rw [rail_step,add_mul,ih,rail_step a x,rail_step a t,fracR_step hx ht,
      fence,rail_step a t,fracR]
    field_simp
    ring

end NewtonGate

#print axioms NewtonGate.rail_step
#print axioms NewtonGate.fracR_pos
#print axioms NewtonGate.fracR_step
#print axioms NewtonGate.fracR_anti
#print axioms NewtonGate.fracR_major
#print axioms NewtonGate.fracR_limit
#print axioms NewtonGate.fence_finite
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem rail_limit {a : ℕ → ℝ} {x t : ℝ} (hx : 0 < x) (hxt : x < t) (ht : t ≤ 1)
    (hs : Summable (fun n => a n * rise n x)) :
    Tendsto (fun N => rail a t N * fracR x t N) atTop (𝓝 0) := by
  let f (N k : ℕ) := if k < N then a k * rise k t * fracR x t N else 0
  have hp := hx.trans hxt
  have hv (k : ℕ) : Tendsto (fun N => f N k) atTop (𝓝 ((fun _ : ℕ => (0:ℝ)) k)) := by
    have h := (fracR_limit hx hxt ht).const_mul (a k * rise k t)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    simp [f,hN]
  have hb : ∀ᶠ N in atTop, ∀ k, ‖f N k‖ ≤ ‖a k * rise k x‖ := by
    filter_upwards with N
    intro k
    unfold f
    split_ifs with h
    · rw [norm_mul,Real.norm_eq_abs (fracR x t N), abs_of_pos (fracR_pos hx hp _)]
      refine (mul_le_mul_of_nonneg_left (fracR_anti hx hxt h.le) (norm_nonneg _)).trans_eq ?_
      rw [← abs_of_pos (fracR_pos hx hp k),← Real.norm_eq_abs,← norm_mul,fracR,
        mul_assoc,mul_div_cancel₀ _ (rise_pos hp k).ne']
    · rw [norm_zero]
      exact norm_nonneg _
  have hh := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hs.norm hv hb
  rw [tsum_zero] at hh
  refine hh.congr' ?_
  filter_upwards with N
  rw [tsum_eq_sum (s := Finset.range N), rail, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
  · exact fun k hk => if_neg (mt Finset.mem_range.mpr hk)

theorem fence_norm {a : ℕ → ℝ} (K : ℝ) {x t : ℝ} (hx : 0 < x) (hxt : x < t)
    (hs : Summable (fun n => a n * rise n x)) :
    Summable (fun n => ‖fence a t K n * rise n x‖) := by
  let b := fun n => |a n|
  let C := ∑' n, b n * rise n x
  have hp := hx.trans hxt
  have hsb : Summable (fun n => b n * rise n x) := by
    refine hs.abs.congr fun n => ?_
    rw [abs_mul,abs_of_pos (rise_pos hx n)]
  refine summable_of_sum_range_le (c := (|K|+C)/(t-x)) (fun n => norm_nonneg _) ?_
  intro N
  calc
    _ ≤ rail (fence b t |K|) x N := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (rise_pos hx n)]
      refine mul_le_mul_of_nonneg_right ?_ (rise_pos hx n).le
      have hv := rise_pos hp n
      rw [fence,fence,abs_div,abs_of_pos (by positivity : 0 < ((n:ℝ)+t) * rise n t)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      unfold rail
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul,abs_of_pos (rise_pos hp i)]
    _ ≤ (|K|+C)/(t-x) := by
      rw [le_div_iff₀ (sub_pos.mpr hxt),fence_finite _ _ hx hp]
      have hb : 0 ≤ rail b t N :=
        Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (rise_pos hp _).le
      refine (sub_le_self _ (mul_nonneg (add_nonneg (abs_nonneg _) hb)
        (fracR_pos hx hp N).le)).trans (add_le_add le_rfl ?_)
      exact hsb.sum_le_tsum _ (fun n _ => mul_nonneg (abs_nonneg _) (rise_pos hx n).le)

theorem fence_sum {a : ℕ → ℝ} (K : ℝ) {x t c : ℝ} (hx : 0 < x) (hxt : x < t)
    (ht : t ≤ 1) (hs : HasSum (fun n => a n * rise n x) c) :
    HasSum (fun n => fence a t K n * rise n x) ((K+c)/(t-x)) := by
  refine (hasSum_iff_tendsto_nat_of_summable_norm (fence_norm K hx hxt hs.summable)).mpr ?_
  have h := ((fracR_limit hx hxt ht).const_mul K).add (rail_limit hx hxt ht hs.summable)
  rw [mul_zero,add_zero] at h
  have hh := ((hs.tendsto_sum_nat.const_add K).sub h).div_const (t-x)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards with N
  rw [← add_mul]
  exact (div_eq_iff (sub_pos.mpr hxt).ne').mpr (fence_finite a K hx (hx.trans hxt) N).symm

end NewtonGate

#print axioms NewtonGate.rail_limit
#print axioms NewtonGate.fence_norm
#print axioms NewtonGate.fence_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

def shield (t d K : ℝ) := fence (fun n => d * level 0 n) t K

theorem shield_sum {x t : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 3/4)
    (d K : ℝ) (hx : 0 < x) (hy : x < 1/2) :
    HasSum (fun n => shield t d K n * rise n x) ((K+d*startValue x)/(t-x)) := by
  apply fence_sum K hx (by linarith) (by linarith)
  have h := (level_sum hx hy 0).mul_left d
  rw [pow_zero,div_one] at h
  exact h.congr_fun fun n => mul_assoc _ _ _

theorem shield_total {x t : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 3/4)
    (d K : ℝ) (hx : 0 < x) (hy : x < 1/2) :
    total (shield t d K) x =
      ((K:ℂ) + d*(sheet x + block correction 2 x)) / ((t:ℂ)-x) := by
  have h := Complex.hasSum_ofReal.mpr (shield_sum ht hu d K hx hy)
  simp only [ofReal_mul, ← poly_real,ofReal_div,ofReal_sub,ofReal_add,base_real hy] at h
  exact h.tsum_eq

theorem shield_positive {t d K : ℝ} (ht : 1/2 ≤ t)
    (h : ∀ᶠ n in atTop, 0 ≤ K + d * rail (level 0) t (n+1)) :
    ∀ᶠ n in atTop, 0 ≤ shield t d K n := by
  filter_upwards [h] with n hn
  have hp : 0 < t := by linarith
  have hr := rise_pos hp n
  refine div_nonneg ?_ (by positivity)
  simpa only [rail,Finset.mul_sum,mul_assoc] using hn

theorem shield_complete {t d K : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 3/4)
    (h : ∀ᶠ n in atTop, 0 ≤ K + d * rail (level 0) t (n+1))
    (y : ℝ) (hy : 0 < y) (hy' : y < t) :
    Summable (fun n => shield t d K n * rise n y) := by
  rcases lt_or_ge y (1/2) with h1|h1
  · exact (shield_sum ht hu d K hy h1).summable
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shield_positive ht h)
  obtain ⟨c,hc,hc'⟩ := exists_between (by linarith : (y+1/4)/2 < 1/2)
  obtain ⟨u,hu1,hu2⟩ := exists_between hc'
  refine extend_sum hN (by linarith : 0 < c) hu1
    (shield_sum ht hu d K (by linarith) hu2).summable
    (G := fun z => ((K:ℂ) + d*(sheet z + block correction 2 z))/((t:ℂ)-z))
    (r := min (t-c) (c-1/4)) ?_ ?_ (by linarith)
    (by rw [← sub_lt_iff_lt_add']; exact lt_min (by linarith) (by linarith))
  · intro z hz
    have hv := (sheet_ball hc' (ball_subset_ball (min_le_right (t-c) (c-1/4)) hz)).1
    have hn : (t:ℂ)-z ≠ 0 := by
      rintro hh
      rw [← sub_eq_zero.mp hh] at hz
      rw [mem_ball,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < t-c)] at hz
      exact hz.not_ge (min_le_left _ _)
    have hd := sheet_diff hv
    have hb := block_diff correction 2
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  filter_upwards [lt_mem_nhds (by linarith : 0 < c), gt_mem_nhds hc'] with x hx hx'
  exact shield_total ht hu d K hx hx'

end NewtonGate

#print axioms NewtonGate.shield_sum
#print axioms NewtonGate.shield_total
#print axioms NewtonGate.shield_positive
#print axioms NewtonGate.shield_complete
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem shield_identity {t d K : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 3/4) (hd : d ≠ 0)
    (h : ∀ᶠ n in atTop, 0 ≤ K + d * rail (level 0) t (n+1))
    {z : ℂ} (hz : z.re < t) :
    target z * Complex.exp ((((t:ℂ)-z)*total (shield t d K) z-K)/d -
      block correction 2 z) = 1 := by
  let U := {w : ℂ | w.re < t}
  let f := fun w : ℂ => target w * Complex.exp
    ((((t:ℂ)-w)*total (shield t d K) w-K)/d - block correction 2 w)
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hg : AnalyticOnNhd ℂ target U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw => (target_diff (lt_of_lt_of_le hw hu)).differentiableWithinAt) hU
  have ha : AnalyticOnNhd ℂ (total (shield t d K)) U :=
    total_analytic (by linarith) (shield_complete ht hu h)
  have hf : AnalyticOnNhd ℂ f U := by
    intro w hw
    have ha' := ha w hw
    have hb := (block_diff correction 2).analyticAt w
    have hv : AnalyticAt ℂ (fun z : ℂ => (t:ℂ)-z) w :=
      analyticAt_const.sub analyticAt_id
    exact (hg w hw).mul (((((hv.mul ha').sub analyticAt_const).div_const (c := (d:ℂ))).sub hb).cexp)
  have hm : ((1/4:ℝ):ℂ) ∈ U := by
    change (((1/4:ℝ):ℂ)).re < t
    rw [ofReal_re]
    linarith
  refine hf.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 1) analyticOnNhd_const (convex_halfSpace_re_lt _).isPreconnected
    hm (near_real (hf _ hm) analyticAt_const ?_) (show z ∈ U from hz)
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1/4),
    gt_mem_nhds (by norm_num : (1/4:ℝ) < 1/2)] with x hx hx'
  have hn : (t:ℂ)-x ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero]
    linarith
  unfold f
  rw [shield_total ht hu d K hx hx',mul_div_cancel₀ _ hn,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hd),add_sub_cancel_right,
    sheet_real hx',target_real hx']

theorem band_of_rail {t d K : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 3/4) (hd : d ≠ 0)
    (h : ∀ᶠ n in atTop, 0 ≤ K + d * rail (level 0) t (n+1))
    {s : ℂ} (hs : 2-2*t < s.re) : riemannZeta s ≠ 0 := by
  intro h0
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
  have hz : (1-s/2).re < t := by rw [sub_re, one_re, div_ofNat_re]; linarith
  have hh := shield_identity ht hu hd h hz
  rw [target, show point (1-s/2) = s by unfold point; ring,
    regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1, h0] at hh
  simp at hh

theorem RH_of_rail {d K : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ n in atTop, 0 ≤ K + d * rail (level 0) (3/4) (n+1)) :
    RiemannHypothesis := by
  apply RH_of_right
  intro s hs
  exact band_of_rail (by norm_num) le_rfl hd h (by linarith)

theorem W_of_rail {d K : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ n in atTop, 0 ≤ K + d * rail (level 0) (3/4) (n+1)) : W :=
  W_of_RH (RH_of_rail hd h)

#check band_of_rail
#check RH_of_rail
#check W_of_rail

end NewtonGate

#print axioms NewtonGate.shield_identity
#print axioms NewtonGate.band_of_rail
#print axioms NewtonGate.RH_of_rail
#print axioms NewtonGate.W_of_rail
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def tilt (e : ℝ) (n : ℕ) := fracR (1/2-e) (1/2) n
def dropSize (e : ℝ) (n : ℕ) := e/((n:ℝ)+1/2)

theorem tilt_zero (e : ℝ) : tilt e 0 = 1 := by simp [tilt,fracR,rise]

theorem tilt_pos {e : ℝ} (hu : e < 1/2) (n : ℕ) : 0 < tilt e n :=
  fracR_pos (by linarith) (by norm_num) n

theorem tilt_step {e : ℝ} (hu : e < 1/2) (n : ℕ) :
    tilt e (n+1) = (1-dropSize e n) * tilt e n := by
  unfold tilt dropSize
  rw [fracR_step (by linarith : 0 < 1/2-e) (by norm_num : (0:ℝ)<1/2),
    sub_sub_cancel]

theorem drop_bounds {e : ℝ} (he : 0 ≤ e) (n : ℕ) :
    0 ≤ dropSize e n ∧ dropSize e n ≤ 2*e := by
  unfold dropSize
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (n:ℝ)+1/2)).mpr
    (by nlinarith [mul_nonneg he (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])⟩

theorem tilt_small {e : ℝ} (he : 0 < e) (hu : e < 1/2) (n : ℕ) :
    tilt e (n+1) < tilt e n := by
  rw [tilt_step hu]
  exact mul_lt_of_lt_one_left (tilt_pos hu n) (sub_lt_self _ (by unfold dropSize; positivity))

theorem tilt_anti {e : ℝ} (he : 0 < e) (hu : e < 1/2) :
    StrictAnti (tilt e) := strictAnti_nat_of_succ_lt (tilt_small he hu)

theorem tilt_le {e : ℝ} (he : 0 < e) (hu : e < 1/2) (n : ℕ) : tilt e n ≤ 1 :=
  ((tilt_anti he hu).antitone (Nat.zero_le n)).trans_eq (tilt_zero e)

theorem tilt_delta {e : ℝ} (hu : e < 1/2) (n : ℕ) :
    tilt e n - tilt e (n+1) = dropSize e n * tilt e n := by
  rw [tilt_step hu]
  ring

theorem tilt_weight {e : ℝ} (he : 0 < e) (hu : e < 1/2) (n : ℕ) :
    tilt e n - tilt e (n+1) ≤ 2*e := by
  rw [tilt_delta hu]
  have h := drop_bounds he.le n
  exact (mul_le_of_le_one_right h.1 (tilt_le he hu n)).trans h.2

theorem tilt_mono {e f : ℝ} (he : 0 < e) (hef : e ≤ f) (hu : f < 1/2) (n : ℕ) :
    tilt f n ≤ tilt e n := by
  induction n with
  | zero => rw [tilt_zero,tilt_zero]
  | succ n ih =>
    have h := hef.trans_lt hu
    rw [tilt_step hu,tilt_step h]
    refine mul_le_mul (sub_le_sub_left ?_ _) ih (tilt_pos hu _).le
      (by linarith [(drop_bounds he.le n).2])
    exact div_le_div_of_nonneg_right hef (by positivity)

theorem tilt_limit {e : ℝ} (he : 0 < e) (hu : e < 1/2) :
    Tendsto (tilt e) atTop (𝓝 0) :=
  fracR_limit (by linarith) (by linarith) (by norm_num)

end NewtonGate

#print axioms NewtonGate.tilt_zero
#print axioms NewtonGate.tilt_pos
#print axioms NewtonGate.tilt_step
#print axioms NewtonGate.drop_bounds
#print axioms NewtonGate.tilt_small
#print axioms NewtonGate.tilt_anti
#print axioms NewtonGate.tilt_le
#print axioms NewtonGate.tilt_delta
#print axioms NewtonGate.tilt_weight
#print axioms NewtonGate.tilt_mono
#print axioms NewtonGate.tilt_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def edge (n : ℕ) := level 0 n * half n

theorem tilt_gap {e : ℝ} (he : 0 < e) (hu : e < 1/2) (n : ℕ) :
    1 - tilt e n ≤ e*(2+2*Real.log n) := by
  induction n with
  | zero => simp [tilt_zero,he.le]
  | succ n ih =>
    rcases eq_or_ne n 0 with h|h
    · subst n
      have hh := tilt_weight he hu 0
      rw [tilt_zero] at hh
      norm_num
      linarith
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hv : tilt e n - tilt e (n+1) ≤ e*(2*(1/((n:ℝ)+1))) := by
      rw [tilt_delta hu]
      refine (mul_le_of_le_one_right (drop_bounds he.le n).1 (tilt_le he hu n)).trans ?_
      unfold dropSize
      field_simp
      nlinarith
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left (log_step_down hp) he.le]

theorem edge_bound (n : ℕ) :
    |edge n| * (2+2*Real.log n) ≤ 2000/((n:ℝ)+1/2) := by
  by_cases hn : 2 ≤ n
  · have h1 : 1 ≤ n := by omega
    have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hl : (1/2:ℝ) ≤ Real.log n :=
      le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
        (Real.log_le_log (by norm_num) ht)
    have hp := half_pos n
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hl' : 0 < Real.log n := by linarith
    rw [edge,abs_mul,abs_of_pos hp,level,abs_neg]
    calc
      _ ≤ 240/(Real.sqrt n * Real.log n) * half n * (6 * Real.log n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (price_bound hn) hp.le)
          (by linarith) (by positivity) (by positivity)
      _ = 1440 * half n / Real.sqrt n := by field_simp; ring
      _ ≤ 2880 * (half n)^2 := by
        rw [div_le_iff₀ hs]
        linarith [mul_le_mul_of_nonneg_left (half_sqrt h1) hp.le]
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)+1/2)]
        linarith [half_upper n]

  have hlt : n < 2 := lt_of_not_ge hn
  interval_cases n
  · simp only [edge,level]
    rw [price_zero,show ((1/4:ℚ):ℝ) = ((2:ℝ)^2)⁻¹ by norm_num,
      Real.log_inv,Real.log_pow]
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    norm_num [half,rise,abs_mul,abs_of_nonneg h]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 60/7)
    norm_num [edge,level,price_one,half,rise,abs_mul,abs_of_nonneg h]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 60/7)]

def spanW (x : ℝ) := x * (1-x)

theorem spanW_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ spanW x :=
  mul_nonneg hx (sub_nonneg.mpr hu)

theorem edge_drop {e : ℝ} (he : 0 < e) (hu : e < 1/2) (n : ℕ) :
    |edge n| * spanW (tilt e n) ≤ 2000*(tilt e n - tilt e (n+1)) := by
  have hp := tilt_pos hu n
  rw [spanW,tilt_delta hu]
  calc
    _ ≤ |edge n| * (tilt e n * (e*(2+2*Real.log n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tilt_gap he hu n) hp.le)
        (abs_nonneg _)
    _ = |edge n| * (2+2*Real.log n)*(e*tilt e n) := by ring
    _ ≤ 2000/((n:ℝ)+1/2) * (e*tilt e n) := mul_le_mul_of_nonneg_right (edge_bound n)
      (by positivity)
    _ = _ := by unfold dropSize; ring

theorem edge_total {e : ℝ} (he : 0 < e) (hu : e < 1/2) (N : ℕ) :
    ∑ j ∈ Finset.range N, |edge j| * spanW (tilt e j) ≤ 2000 := by
  refine (sum_le_sum (fun j (_ : j ∈ Finset.range N) => edge_drop he hu j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub' (tilt e),tilt_zero]
  linarith [tilt_pos hu N]

end NewtonGate

#print axioms NewtonGate.tilt_gap
#print axioms NewtonGate.edge_bound
#print axioms NewtonGate.spanW_nonneg
#print axioms NewtonGate.edge_drop
#print axioms NewtonGate.edge_total
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem unit_approx {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (k : ℕ) :
    1 - (k:ℝ)*x ≤ (1-x)^k ∧
      (1-x)^k ≤ 1 - (k:ℝ)*x + (k:ℝ)^2 * x^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := sub_nonneg.mpr hu
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 h)
      linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) (sq_nonneg x)]
    refine (mul_le_mul_of_nonneg_right ih.2 h).trans ?_
    have h1 : 0 ≤ (k:ℝ)^2*x^3 := by positivity
    have h2 : 0 ≤ ((k:ℝ)+1)*x^2 := by positivity
    linarith

theorem spanW_step {x y k : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (hy : 0 ≤ y) (hv : y ≤ 1) (hk : 2 ≤ k) :
    (1-k*x)*spanW y + x*y/2 ≤ spanW ((1-x)*y) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hv)
  have h2 := mul_nonneg (sub_nonneg.mpr hu) hy
  have h3 : 0 ≤ (k-1)*(1-y)+(1-x)*y-1/2 := by linarith
  unfold spanW
  linarith [mul_nonneg (mul_nonneg hx hy) h3]

theorem unit_prop {e x y z : ℝ} {k : ℕ} (hk : 2 ≤ (k:ℝ)) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hu : x ≤ 2*e) (hw : 2*e ≤ 1/2) (hg : (k:ℝ)*x ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1)
    (h : |y^k-z| ≤ 4*(k:ℝ)^2*e * spanW y) :
    |((1-x)*y)^k-(1-(k:ℝ)*x)*z| ≤ 4*(k:ℝ)^2*e * spanW ((1-x)*y) := by
  have hxy : x ≤ 1/2 := hu.trans hw
  have h0 := sub_nonneg.mpr hg
  have hp : 0 ≤ 4*(k:ℝ)^2*e := by positivity
  have h1 := unit_approx hx (by linarith) k
  have h2 : y^k ≤ y := pow_le_of_le_one hy hv
    (by intro heq; rw [heq,Nat.cast_zero] at hk; linarith)
  have h3 : |((1-x)^k - (1-(k:ℝ)*x)) * y^k| ≤ (k:ℝ)^2*x^2 * y := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h1.1) (pow_nonneg hy _))]
    exact mul_le_mul (by linarith) h2 (pow_nonneg hy _) (by positivity)
  have h4 : (k:ℝ)^2*x^2 * y ≤ 4*(k:ℝ)^2*e*(x*y/2) := by
    linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (k:ℝ)^2*x*y)]
  rw [mul_pow,show (1-x)^k*y^k-(1-(k:ℝ)*x)*z =
      (1-(k:ℝ)*x)*(y^k-z)+((1-x)^k-(1-(k:ℝ)*x))*y^k by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1-(k:ℝ)*x),abs_of_nonneg h0]
  refine (add_le_add (mul_le_mul_of_nonneg_left h h0) (h3.trans h4)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (spanW_step hx hxy hy hv hk) hp]

end NewtonGate

#print axioms NewtonGate.unit_approx
#print axioms NewtonGate.spanW_step
#print axioms NewtonGate.unit_prop
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem tilt_power {e : ℝ} {k : ℕ} (hk : 0 < k) (he : 0 < e)
    (hu : e ≤ 1/4) (ht : (k:ℝ)*e < 1/2) (n : ℕ) :
    |tilt e n ^ k - tilt (k*e) n| ≤ 4*(k:ℝ)^2*e * spanW (tilt e n) := by
  have hu' : e < 1/2 := by linarith
  by_cases h1 : k = 1
  · subst k
    rw [Nat.cast_one,one_mul,pow_one,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (spanW_nonneg (tilt_pos hu' n).le (tilt_le he hu' n))
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  induction n with
  | zero => simp [tilt_zero,spanW]
  | succ n ih =>
    have h2 := drop_bounds he.le n
    have hg : (k:ℝ)*dropSize e n ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
    rw [tilt_step hu',tilt_step ht,show dropSize (k*e) n = k * dropSize e n by
      unfold dropSize; rw [mul_div_assoc]]
    exact unit_prop hk' he.le h2.1 h2.2 (by linarith) hg
      (tilt_pos hu' n).le (tilt_le he hu' n) ih

theorem tilt_power_sum {e : ℝ} {k : ℕ} (hk : 0 < k) (he : 0 < e)
    (hu : e ≤ 1/4) (ht : (k:ℝ)*e < 1/2) (N : ℕ) :
    |(∑ n ∈ Finset.range N, edge n * tilt e n ^ k) -
          ∑ n ∈ Finset.range N, edge n * tilt (k*e) n| ≤ 8000*(k:ℝ)^2*e := by
  rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : 0 ≤ 4*(k:ℝ)^2*e := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.range N, 4*(k:ℝ)^2*e * (|edge n| * spanW (tilt e n)) := by
      refine sum_le_sum fun n _ => ?_
      rw [← mul_sub,abs_mul,mul_left_comm (4*(k:ℝ)^2*e)]
      exact mul_le_mul_of_nonneg_left (tilt_power hk he hu ht n) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (edge_total he (by linarith) N) hp]

end NewtonGate

#print axioms NewtonGate.tilt_power
#print axioms NewtonGate.tilt_power_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem correction_at_zero : correction 0 = 2*Real.log (2*Real.pi) - Real.log 16 := by
  have h := data_bern 0
  simp [correction,level,price_log,values,alt] at h ⊢
  linarith

theorem correction_at_one : correction 1 = -(2*Real.log (2*Real.pi)) := by
  have h := data_bern 0
  have g := data_bern 1
  simp [correction,level,price_log,values,alt,Finset.sum_range_succ] at h g ⊢
  linarith

theorem start_affine (x : ℝ) :
    startValue x = data x + (2-2*x)*Real.log (2*Real.pi) - Real.log 16 := by
  simp [startValue,Finset.sum_range_succ,correction_at_zero,correction_at_one,rise]
  ring

theorem target_at_half : (target ((1/2:ℝ):ℂ)).re = 1/8 := by
  rw [target,show point ((1/2:ℝ):ℂ) = 1 by norm_num [point],
    regularZeta_formula (by norm_num : 0 < (1:ℂ).re)]
  norm_num

theorem data_re {x : ℝ} (hx : x < 1/2) :
    data x = - Real.log (target x).re := by
  have h := congrArg Complex.re (target_real hx)
  rw [← ofReal_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,one_re] at h
  have hh := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h)
    (Real.exp_pos _).ne',Real.log_exp,Real.log_one] at hh
  linarith

def edgeView (e : ℝ) := -Real.log (target ((1/2-e:ℝ):ℂ)).re +
  (2-2*(1/2-e))*Real.log (2*Real.pi) - Real.log 16

theorem edgeView_eq {e : ℝ} (he : 0 < e) :
    startValue (1/2-e) = edgeView e := by
  rw [start_affine,data_re (by linarith)]
  rfl

theorem edgeView_zero : edgeView 0 = Real.log Real.pi := by
  unfold edgeView
  rw [sub_zero,target_at_half,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_pos.ne',
    show (1/8:ℝ)=((2:ℝ)^3)⁻¹ by norm_num, Real.log_inv,
    show (16:ℝ)=2^4 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem edgeView_cont : ContinuousAt edgeView 0 := by
  have h : ContinuousAt (fun e : ℝ => (target ((1/2-e:ℝ):ℂ)).re) 0 := by
    have hf : ContinuousAt (fun e : ℝ => ((1/2-e:ℝ):ℂ)) 0 := by fun_prop
    have hg : ContinuousAt (fun e : ℝ => target ((1/2-e:ℝ):ℂ)) 0 :=
      (target_diff (z:=((1/2-0:ℝ):ℂ)) (by norm_num)).continuousAt.comp
        (f:=fun e : ℝ => ((1/2-e:ℝ):ℂ)) hf
    exact continuous_re.continuousAt.comp (f:=fun e : ℝ => target ((1/2-e:ℝ):ℂ)) hg
  have hx := h.log (show (target ((1/2-0:ℝ):ℂ)).re ≠ 0 by rw [sub_zero,target_at_half]; norm_num)
  exact (hx.neg.add (by fun_prop :
    ContinuousAt (fun e : ℝ => (2-2*(1/2-e))*Real.log (2*Real.pi)) 0)).sub continuousAt_const

end NewtonGate

#print axioms NewtonGate.correction_at_zero
#print axioms NewtonGate.correction_at_one
#print axioms NewtonGate.start_affine
#print axioms NewtonGate.target_at_half
#print axioms NewtonGate.data_re
#print axioms NewtonGate.edgeView_eq
#print axioms NewtonGate.edgeView_zero
#print axioms NewtonGate.edgeView_cont
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def assay (f : ℝ → ℝ) (e : ℝ) := ∑' n, edge n * f (tilt e n)

def light (f : ℝ → ℝ) := ∀ {e : ℝ}, 0 < e → e < 1/2 →
    Summable (fun n => edge n * f (tilt e n))

theorem edge_sum {e : ℝ} (he : 0 < e) (hu : e < 1/2) :
    HasSum (fun n => edge n * tilt e n) (edgeView e) := by
  have h := level_sum (by linarith : 0 < 1/2-e) (by linarith) 0
  rw [pow_zero,div_one,edgeView_eq he] at h
  refine h.congr_fun fun n => ?_
  have hp := half_pos n
  change level 0 n * half n * (rise n (1/2-e)/half n) = _
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem light_power {k : ℕ} (hk : 0 < k) : light (fun x => x^k) := by
  intro e he hu
  refine Summable.of_norm_bounded (edge_sum he hu).summable.norm ?_
  intro n
  rw [norm_mul,norm_mul,Real.norm_eq_abs (tilt e n ^ k),
    Real.norm_eq_abs (tilt e n),abs_of_pos (pow_pos (tilt_pos hu n) k),
    abs_of_pos (tilt_pos hu n)]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (tilt_pos hu n).le
    (tilt_le he hu n) hk.ne') (norm_nonneg _)

theorem assay_power_bound {e : ℝ} {k : ℕ} (hk : 0 < k) (he : 0 < e)
    (hu : e ≤ 1/4) (ht : (k:ℝ)*e < 1/2) :
    |assay (fun x => x^k) e - edgeView (k*e)| ≤ 8000*(k:ℝ)^2*e := by
  have h1 := (light_power hk he (by linarith)).hasSum.tendsto_sum_nat
  have h2 := (edge_sum (by positivity : 0 < (k:ℝ)*e) ht).tendsto_sum_nat
  exact le_of_tendsto (h1.sub h2).abs (Eventually.of_forall (tilt_power_sum hk he hu ht))

theorem assay_power_limit {k : ℕ} (hk : 0 < k) {q : ℕ → ℝ}
    (hp : ∀ n, 0 < q n) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => assay (fun x => x^k) (q n)) atTop (𝓝 (Real.log Real.pi)) := by
  have h := hq.const_mul (k:ℝ)
  rw [mul_zero] at h
  have hv := edgeView_cont.tendsto.comp h
  rw [edgeView_zero] at hv
  have hm := hq.const_mul (8000*(k:ℝ)^2)
  rw [mul_zero] at hm
  have hs := hv.sub hm
  have ha := hv.add hm
  rw [sub_zero] at hs
  rw [add_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs ha ?_ ?_
  all_goals
    filter_upwards [hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hn'
    have hb := abs_le.mp (assay_power_bound hk (hp n) hn.le hn')
    simp only [Function.comp_apply]
    linarith

end NewtonGate

#print axioms NewtonGate.edge_sum
#print axioms NewtonGate.light_power
#print axioms NewtonGate.assay_power_bound
#print axioms NewtonGate.assay_power_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

inductive bare : (ℝ → ℝ) → Prop
| mon {k : ℕ} (hk : 0 < k) : bare (fun x => x^k)
| mix (a b : ℝ) {f g : ℝ → ℝ} (hf : bare f) (hg : bare g) :
    bare (fun x => a * f x + b * g x)

theorem bare.var : bare (fun x => x) := by
  simpa only [pow_one] using bare.mon (by decide : 0 < 1)

theorem bare.shift {f : ℝ → ℝ} (hf : bare f) (k : ℕ) :
    bare (fun x => x^k * f x) := by
  induction hf with
  | @mon j hj =>
    simpa only [pow_add] using bare.mon (by omega : 0 < k+j)
  | @mix a b f g _ _ ih ig =>
    rw [show (fun x => x^k * (a * f x + b * g x)) =
         (fun x => a * (x^k * f x) + b * (x^k * g x)) by funext x; ring]
    exact bare.mix a b ih ig

theorem bare.product {f g : ℝ → ℝ} (hf : bare f) (hg : bare g) :
    bare (fun x => f x * g x) := by
  induction hf with
  | @mon j hj => exact hg.shift j
  | @mix a b f h _ _ ih ig =>
    rw [show (fun x => (a * f x + b * h x) * g x) =
         (fun x => a * (f x * g x) + b * (h x * g x)) by funext x; ring]
    exact bare.mix a b ih ig

theorem light.mix {f g : ℝ → ℝ} (hf : light f) (hg : light g) (a b : ℝ)
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) :
    HasSum (fun n => edge n * (a * f (tilt e n) + b * g (tilt e n)))
      (a * assay f e + b * assay g e) := by
  refine (((hf he hu).hasSum.mul_left a).add ((hg he hu).hasSum.mul_left b)).congr_fun ?_
  intro n
  ring

theorem bare.light {f : ℝ → ℝ} (hf : bare f) : light f := by
  induction hf with
  | mon hk => exact light_power hk
  | mix a b _ _ ih ig => exact fun he hu => (light.mix ih ig a b he hu).summable

theorem bare.limit {f : ℝ → ℝ} (hf : bare f) {q : ℕ → ℝ}
    (hp : ∀ n, 0 < q n) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => assay f (q n)) atTop (𝓝 (f 1 * Real.log Real.pi)) := by
  induction hf with
  | mon hk =>
    simp only [one_pow,one_mul]
    exact assay_power_limit hk hp hq
  | @mix a b f g hf hg ih ig =>
    rw [add_mul,mul_assoc,mul_assoc b]
    refine ((ih.const_mul a).add (ig.const_mul b)).congr' ?_
    filter_upwards [hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
    exact (light.mix hf.light hg.light a b (hp n) hn).tsum_eq.symm

end NewtonGate

#print axioms NewtonGate.bare.var
#print axioms NewtonGate.bare.shift
#print axioms NewtonGate.bare.product
#print axioms NewtonGate.light.mix
#print axioms NewtonGate.bare.light
#print axioms NewtonGate.bare.limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def cubic (y : ℝ) := 3*(y*y)+(-2)*(y*y*y)
def march : ℕ → ℝ → ℝ
  | 0 => fun y => y
  | l+1 => fun y => cubic (march l y)

theorem march_bare (l : ℕ) : bare (march l) := by
  induction l with
  | zero => exact bare.var
  | succ l ih =>
    exact bare.mix 3 (-2) (ih.product ih) ((ih.product ih).product ih)

theorem cubic_sym (y : ℝ) : cubic (1-y) = 1-cubic y := by unfold cubic; ring

theorem cubic_nonneg {y : ℝ} (hy : y ≤ 1) : 0 ≤ cubic y := by
  rw [show cubic y = y^2*(3-2*y) by unfold cubic; ring]
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem march_sym (y : ℝ) (l : ℕ) : march l (1-y) = 1-march l y := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [march,ih,cubic_sym]

theorem march_range {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) (l : ℕ) :
    0 ≤ march l y ∧ march l y ≤ 1 := by
  induction l with
  | zero => exact ⟨hy,hu⟩
  | succ l ih =>
    rw [march]
    refine ⟨cubic_nonneg ih.2,?_⟩
    have hh := cubic_nonneg (by linarith [ih.1] : 1-march l y ≤ 1)
    rw [cubic_sym] at hh
    linarith

theorem cubic_decrease {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) (hu : y ≤ 1/2-d) :
    cubic y ≤ (1-d)*y := by
  have h : d ≤ (1-y)*(1-2*y) := by
    nlinarith [mul_le_mul (by linarith : 1/2 ≤ 1-y) (by linarith : 2*d ≤ 1-2*y)
      (by positivity) (by linarith)]
  unfold cubic
  linarith [mul_le_mul_of_nonneg_right h hy]

theorem march_off {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) (hu : y ≤ 1/2-d)
    (l : ℕ) : march l y ≤ (1-d)^l * y := by
  induction l with
  | zero => simp [march]
  | succ l ih =>
    have hf : 0 ≤ 1-d := by linarith
    have h1 : (1-d)^l ≤ 1 := pow_le_one₀ hf (by linarith)
    have hl : march l y ≤ 1/2-d :=
      (ih.trans (mul_le_of_le_one_left hy h1)).trans hu
    rw [march,pow_succ',mul_assoc]
    exact (cubic_decrease (march_range hy (by linarith) l).1 hd hl).trans
      (mul_le_mul_of_nonneg_left ih hf)

theorem march_one (l : ℕ) : march l 1 = 1 := by
  induction l with
  | zero => rfl
  | succ l ih => norm_num [march,ih,cubic]

theorem march_limit {q : ℕ → ℝ} (hp : ∀ n, 0 < q n) (hq : Tendsto q atTop (𝓝 0))
    (l : ℕ) : Tendsto (fun n => assay (march l) (q n)) atTop (𝓝 (Real.log Real.pi)) := by
  simpa only [march_one,one_mul] using (march_bare l).limit hp hq

end NewtonGate

#print axioms NewtonGate.march_bare
#print axioms NewtonGate.cubic_sym
#print axioms NewtonGate.cubic_nonneg
#print axioms NewtonGate.march_sym
#print axioms NewtonGate.march_range
#print axioms NewtonGate.cubic_decrease
#print axioms NewtonGate.march_off
#print axioms NewtonGate.march_one
#print axioms NewtonGate.march_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def mark (x : ℝ) : ℝ := if 1/2 < x then 1 else 0

def clip (e d x : ℝ) := min (2*d+2*e) (max 0 (x-1/2+d+2*e))

theorem clip_nonneg {e d : ℝ} (he : 0 < e) (hd : 0 < d) (x : ℝ) :
    0 ≤ clip e d x := le_min (by positivity) (le_max_left _ _)

theorem clip_mono (e d : ℝ) : Monotone (clip e d) := by
  intro x y h
  unfold clip
  gcongr

theorem clip_linear {e d x : ℝ}
    (hl : 1/2-d-2*e ≤ x) (hu : x ≤ 1/2+d) :
    clip e d x = x-1/2+d+2*e := by
  unfold clip
  rw [max_eq_right (by linarith : 0 ≤ x-1/2+d+2*e),min_eq_right (by linarith)]

theorem mark_range {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) (l : ℕ) :
    |mark x - march l x| ≤ 1 := by
  have h := march_range hl hu l
  rw [abs_le,mark]
  split <;> constructor <;> linarith [h.1,h.2]

theorem mark_off {x d : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) (hd : 0 < d)
    (h : x ≤ 1/2-d ∨ 1/2+d ≤ x) (l : ℕ) :
    |mark x - march l x| ≤ 2*(1-d)^l * spanW x := by
  have ha := march_range hl hu l
  rcases h with h|h
  · rw [mark,if_neg (by linarith : ¬1/2 < x),zero_sub,abs_neg,abs_of_nonneg ha.1]
    refine (march_off hl hd h l).trans ?_
    have hp : 0 ≤ (1-d)^l*x := mul_nonneg (pow_nonneg (by linarith) _) hl
    unfold spanW
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 2*(1-x)) hp]
  rw [mark,if_pos (by linarith : 1/2 < x),abs_of_nonneg (sub_nonneg.mpr ha.2),← march_sym]
  refine (march_off (sub_nonneg.mpr hu) hd (by linarith) l).trans ?_
  have hp : 0 ≤ (1-d)^l*(1-x) :=
    mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr hu)
  unfold spanW
  linarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 2*x) hp]

end NewtonGate

#print axioms NewtonGate.clip_nonneg
#print axioms NewtonGate.clip_mono
#print axioms NewtonGate.clip_linear
#print axioms NewtonGate.mark_range
#print axioms NewtonGate.mark_off
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem cut_item {d e : ℝ} (hd : 0 < d) (hd' : d ≤ 1/4)
    (he : 0 < e) (hu : e < 1/2) (l n : ℕ) :
    |edge n * mark (tilt e n) - edge n * march l (tilt e n)| ≤
       2*(1-d)^l * (|edge n| * spanW (tilt e n)) +
         32000 * (clip e d (tilt e n) - clip e d (tilt e (n+1))) := by
  rw [← mul_sub,abs_mul]
  have hp := (tilt_pos hu n).le
  have hl := tilt_le he hu n
  have hh := (tilt_small he hu n).le
  by_cases h : tilt e n ≤ 1/2-d ∨ 1/2+d ≤ tilt e n
  · refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (clip_mono e d hh)))
    rw [mul_left_comm (2*(1-d)^l)]
    exact mul_le_mul_of_nonneg_left (mark_off hp hl hd h l) (abs_nonneg _)
  push Not at h
  have h1 := h.1
  have h2 := h.2
  have h3 := tilt_weight he hu n
  have h4 : 1 ≤ 16 * spanW (tilt e n) := by
    unfold spanW
    linarith [mul_le_mul (by linarith : 1/4 ≤ tilt e n)
      (by linarith : 1/4 ≤ 1 - tilt e n) (by norm_num) hp]
  refine le_add_of_nonneg_of_le (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
    (mul_nonneg (abs_nonneg _) (spanW_nonneg hp hl))) ?_
  rw [clip_linear (by linarith : 1/2-d-2*e ≤ tilt e n) h2.le,
    clip_linear (by linarith : 1/2-d-2*e ≤ tilt e (n+1)) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg (edge n)),edge_drop he hu n,
    mul_le_mul_of_nonneg_left (mark_range hp hl l) (abs_nonneg (edge n))]

theorem cut_sum {d e : ℝ} (hd : 0 < d) (hd' : d ≤ 1/4)
    (he : 0 < e) (hu : e < 1/2) (l N : ℕ) :
    |(∑ n ∈ Finset.range N, edge n * mark (tilt e n)) -
          ∑ n ∈ Finset.range N, edge n * march l (tilt e n)| ≤
        4000*(1-d)^l + 64000*(d+e) := by
  rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun n (_ : n ∈ Finset.range N) => cut_item hd hd' he hu l n)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun n => clip e d (tilt e n))]
  have hc : clip e d (tilt e 0) ≤ 2*d+2*e := min_le_left _ _
  linarith [clip_nonneg he hd (tilt e N),mul_le_mul_of_nonneg_left
    (edge_total he hu N) (by exact pow_nonneg (by linarith) _ : 0 ≤ (1-d)^l)]

end NewtonGate

#print axioms NewtonGate.cut_item
#print axioms NewtonGate.cut_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem rise_continuous (n : ℕ) : Continuous (rise n) := by
  induction n with
  | zero =>
    rw [show rise 0 = fun _ => 1 from funext Ring.multichoose_zero_right]
    exact continuous_const
  | succ n ih =>
    rw [show rise (n+1) = fun x => ((n:ℝ)+1)⁻¹ * (((n:ℝ)+x)*rise n x)
      from funext (rise_step n)]
    fun_prop

theorem tilt_choose (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ tilt e (n+1) = 1/2 := by
  have he : rise (n+1) 0 = 0 := by
    induction n with
    | zero => simp [rise]
    | succ n ih => rw [rise_step,ih,mul_zero,mul_zero]
  have hc : Continuous (fun e => tilt e (n+1)) := by
    unfold tilt fracR
    have h : Continuous (fun e : ℝ => 1/2-e) := by fun_prop
    exact ((rise_continuous (n+1)).comp h).div_const _
  have hz : tilt 0 (n+1) = 1 := by
    unfold tilt fracR
    rw [sub_zero,div_self (rise_pos (by norm_num : (0:ℝ) < 1/2) _).ne']
  have hu : tilt (1/2) (n+1) = 0 := by
    unfold tilt fracR
    rw [sub_self,he,zero_div]
  obtain ⟨e,he,hh⟩ := intermediate_value_Icc' (f:=fun e => tilt e (n+1))
    (by norm_num : (0:ℝ) ≤ 1/2) hc.continuousOn (show (1/2:ℝ) ∈
      Icc (tilt (1/2) (n+1)) (tilt 0 (n+1)) by rw [hu,hz]; norm_num)
  change tilt e (n+1) = 1/2 at hh
  refine ⟨e,lt_of_le_of_ne he.1 ?_,lt_of_le_of_ne he.2 ?_,hh⟩
  · intro h
    rw [← h,hz] at hh
    norm_num at hh
  · intro h
    rw [h,hu] at hh
    norm_num at hh

theorem tilt_chosen_limit {q : ℕ → ℝ} (hp : ∀ n, 0 < q n)
    (hu : ∀ n, q n < 1/2) (hh : ∀ n, tilt (q n) (n+1) = 1/2) :
    Tendsto q atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall (fun n => ha.trans (hp n)),?_⟩
  intro b hb
  rcases lt_or_ge b (1/2) with h|h
  · filter_upwards [(tilt_limit hb h).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    by_contra! he
    have hc := tilt_mono hb he (hu n) (n+1)
    rw [hh] at hc
    exact (hc.trans_lt ((tilt_small hb h n).trans hn)).false
  exact Eventually.of_forall fun n => (hu n).trans_le h

end NewtonGate

#print axioms NewtonGate.rise_continuous
#print axioms NewtonGate.tilt_choose
#print axioms NewtonGate.tilt_chosen_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem mark_exact {e : ℝ} (he : 0 < e) (hu : e < 1/2) {m : ℕ}
    (hm : tilt e m = 1/2) :
    HasSum (fun j => edge j * mark (tilt e j)) (rail (level 0) (1/2) m) := by
  have h0 : (∑ j ∈ Finset.range m, edge j * mark (tilt e j)) =
      rail (level 0) (1/2) m := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hh := tilt_anti he hu (mem_range.mp hj)
    rw [hm] at hh
    rw [mark,if_pos hh,mul_one]
    rfl
  rw [← h0]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  have hh := (tilt_anti he hu).antitone (le_of_not_gt (mt mem_range.mpr hj))
  rw [hm] at hh
  rw [mark,if_neg hh.not_gt,mul_zero]

theorem mark_cut {e d : ℝ} (he : 0 < e) (hu : e < 1/2) {m : ℕ}
    (hm : tilt e m = 1/2) (hd : 0 < d) (hd' : d ≤ 1/4) (l : ℕ) :
    |rail (level 0) (1/2) m - assay (march l) e| ≤
        4000*(1-d)^l + 64000*(d+e) := by
  have h1 := (mark_exact he hu hm).tendsto_sum_nat
  have h2 := ((march_bare l).light he hu).hasSum.tendsto_sum_nat
  exact le_of_tendsto (h1.sub h2).abs (Eventually.of_forall (cut_sum hd hd' he hu l))

theorem rail_half_limit :
    Tendsto (fun n => rail (level 0) (1/2) (n+1)) atTop (𝓝 (Real.log Real.pi)) := by
  choose q hp hu hh using tilt_choose
  have hq := tilt_chosen_limit hp hu hh
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨d,hd,hd'⟩ := exists_between
    (show (0:ℝ) < min (1/4) (r/256000) by positivity)
  have ha := (lt_min_iff.mp hd').1
  have hb := (lt_min_iff.mp hd').2
  obtain ⟨l,hl⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith : 0 ≤ 1-d) (by linarith)).eventually
      (gt_mem_nhds (show 0 < r/16000 by positivity))).exists
  filter_upwards [hq.eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.mp (march_limit hp hq l) (r/4) (by positivity)] with n hn hn'
  rw [Real.dist_eq] at hn' ⊢
  have h := mark_cut (hp n) (hu n) (hh n) hd ha.le l
  have h1 := abs_sub_le (rail (level 0) (1/2) (n+1))
    (assay (march l) (q n)) (Real.log Real.pi)
  change (1-d)^l < r/16000 at hl
  linarith

theorem rail_half_eventual :
    ∀ᶠ n in atTop, 0 < rail (level 0) (1/2) (n+1) :=
  rail_half_limit.eventually (lt_mem_nhds (Real.log_pos (by linarith [Real.pi_gt_three])))

#check rail_half_limit
#check rail_half_eventual

end NewtonGate

#print axioms NewtonGate.mark_exact
#print axioms NewtonGate.mark_cut
#print axioms NewtonGate.rail_half_limit
#print axioms NewtonGate.rail_half_eventual
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem chip_scale (a : ℝ) (j k : ℕ) : chip a j k = a * chip 1 j k := by
  unfold chip
  split <;> ring

theorem row_scale (a : ℝ) (j N d : ℕ) :
    seriesRow a j N d = a^d * seriesRow 1 j N d := by
  unfold seriesRow
  induction d generalizing N with
  | zero => simp [tally]
  | succ d ih =>
    rw [tally,tally,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [ih,chip_scale a j k,pow_succ]
    ring

theorem row_pos {j N : ℕ} (h : j < N) (d : ℕ) : 0 < seriesRow 1 j N d := by
  unfold seriesRow
  induction d generalizing N with
  | zero => rw [tally]; norm_num
  | succ d ih =>
    rw [tally]
    have hnn (k : ℕ) (_ : k ∈ Finset.range N) :
        0 ≤ chip 1 j k * tally 1 j d (k+1) :=
      mul_nonneg (by unfold chip; split <;> positivity) (tally_nonneg zero_le_one _ _ _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (mem_range.mpr h))
    rw [chip,if_pos le_rfl]
    exact mul_pos (by positivity) (ih (lt_add_one j))

def place (j n d : ℕ) :=
  seriesRow 1 j (n+1) d / seriesRow 1 0 (n+1) d

theorem place_nonneg (j n d : ℕ) : 0 ≤ place j n d :=
  div_nonneg (tally_nonneg zero_le_one _ _ _) (row_pos (Nat.succ_pos n) _).le

theorem place_first (n d : ℕ) : place 0 n d = 1 :=
  div_self (row_pos (Nat.succ_pos n) d).ne'

theorem place_end {n j : ℕ} (h : n < j) (d : ℕ) : place j n (d+1) = 0 := by
  rw [place,seriesRow,tally_empty 1 h,zero_div]

theorem place_step {a : ℝ} (ha : 0 < a) (hu : a < 1) {j n d : ℕ}
    (hd : bill a 0 (n+1) ≤ (d:ℝ)+1) (hj : j ≤ n) :
    place (j+1) n (d+1) ≤ (1-a/((j:ℝ)+1))*place j n (d+1) := by
  have hm := tally_chain ha.le hu hd (Nat.lt_succ_of_le hj)
  rw [row_scale a,row_scale a,mul_left_comm (1-a/((j:ℝ)+1))] at hm
  unfold place
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_iff_right₀ (pow_pos ha _)).mp hm)
    (row_pos (Nat.succ_pos n) _).le

end NewtonGate

#print axioms NewtonGate.chip_scale
#print axioms NewtonGate.row_scale
#print axioms NewtonGate.row_pos
#print axioms NewtonGate.place_nonneg
#print axioms NewtonGate.place_first
#print axioms NewtonGate.place_end
#print axioms NewtonGate.place_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem lag_lower {x : ℝ} {f : ℕ → ℝ} (hx : 0 ≤ x) (hf : ∀ n, 0 ≤ f n)
    (d : ℕ) : x*f d ≤ lag x f (d+1) := by
  have hh : 0 ≤ lag x f d := by
    induction d with
    | zero => rw [lag]
    | succ d ih => rw [lag]; exact mul_nonneg hx (add_nonneg (hf _) ih)
  rw [lag]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) hx

theorem row_count (j N d : ℕ) :
    (∑ k ∈ Finset.range N, chip 1 j k) * seriesRow 1 j N d ≤
      ((d:ℝ)+1) * seriesRow 1 j N (d+1) := by
  rw [Finset.sum_mul,← Nat.cast_succ,tally_count]
  exact sum_le_sum fun k _ =>
    lag_lower (by unfold chip; split <;> positivity)
      (fun n => tally_nonneg zero_le_one _ n _) d

theorem log_step_up {x : ℝ} (hx : 0 < x) :
    Real.log (x+1)-Real.log x ≤ 1/x := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)
  rw [Real.log_div (by positivity) hx.ne',add_div,div_self hx.ne'] at h
  linarith

theorem row_log (j N : ℕ) :
    Real.log ((N:ℝ)+1) - Real.log ((j:ℝ)+1) ≤ ∑ k ∈ Finset.range N, chip 1 j k := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero,zero_add,Real.log_one,Finset.sum_range_zero]
    linarith [Real.log_nonneg (by simp : 1 ≤ (j:ℝ)+1)]
  | succ N ih =>
    rw [Nat.cast_succ,Finset.sum_range_succ]
    rcases le_or_gt j N with h|h
    · rw [chip,if_pos h]
      linarith [log_step_up (show 0 < (N:ℝ)+1 by positivity)]
    have h1 : (N:ℝ)+1 ≤ j := by exact_mod_cast h
    have h2 := Real.log_le_log (by positivity : 0 < (N:ℝ)+1+1)
      (show (N:ℝ)+1+1 ≤ j+1 by linarith)
    refine le_trans (sub_nonpos.mpr h2) ?_
    rw [chip,if_neg (not_le.mpr h),add_zero]
    exact sum_nonneg fun _ _ => by unfold chip; split <;> positivity

theorem row_prev_bound (j n d : ℕ) :
    (Real.log (((n:ℝ)+1)+1) - Real.log ((j:ℝ)+1)) * seriesRow 1 j (n+1) d ≤
      ((d:ℝ)+1) * seriesRow 1 j (n+1) (d+1) := by
  have h := row_log j (n+1)
  rw [Nat.cast_succ] at h
  exact (mul_le_mul_of_nonneg_right h (tally_nonneg zero_le_one j d _)).trans
    (row_count j _ d)

end NewtonGate

#print axioms NewtonGate.lag_lower
#print axioms NewtonGate.row_count
#print axioms NewtonGate.log_step_up
#print axioms NewtonGate.row_log
#print axioms NewtonGate.row_prev_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem real_regular_bound {s : ℝ} (hs : 1 ≤ s) :
    ‖regularZeta (s:ℂ)‖ ≤ s * (2*s-1) := by
  have hs' : 0 < s := by linarith
  rw [regularZeta_formula (by simpa using hs' : 0 < (s:ℂ).re)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,← ofReal_one,← ofReal_sub,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs',abs_of_nonneg (sub_nonneg.mpr hs)]
  have hb := fracMellin_bound (s:=(s:ℂ)) (by rw [ofReal_re]; linarith)
  linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hs'.le (sub_nonneg.mpr hs))]

theorem target_bound {x : ℝ} (hx : x < 1/2) :
    0 < (target x).re ∧
     (target x).re ≤ (2-2*x)*(2*(2-2*x)-1)^2/8 := by
  have hs : 1 < 2 - 2*x := by linarith
  have hh : 0 < 3/4-x := by linarith
  constructor
  · have h := riemannZeta_re_pos_of_one_lt hs
    rw [target,regular_real hx,show (3/4:ℂ)-x = ((3/4-x:ℝ):ℂ) by simp,
      show (2:ℂ) = ((2:ℝ):ℂ) by simp,← ofReal_div,← ofReal_mul,ofReal_re]
    have hp := sub_pos.mpr hs
    positivity
  refine (re_le_norm _).trans ?_
  rw [target,point_real,norm_mul,norm_div,norm_ofNat,
    show (3/4:ℂ)-x = ((3/4-x:ℝ):ℂ) by simp,norm_real,Real.norm_eq_abs,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (real_regular_bound hs.le) (by positivity :
    0 ≤ (3/4-x)/2)).trans_eq ?_
  ring

end NewtonGate

#print axioms NewtonGate.real_regular_bound
#print axioms NewtonGate.target_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Finset Metric
open scoped Topology ComplexOrder

namespace NewtonGate

theorem thin_log {s : ℝ} (hs : 1 < s) (hu : s ≤ 2) :
    Real.log (s*(2*s-1)^2/8) + Real.log 16 < s * Real.log (2*Real.pi) := by
  have hp : 0 < s := by linarith
  have hq : 0 < 2*s-1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < s/2)
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < (2*s-1)/3)
  rw [Real.log_div hp.ne' (by norm_num)] at h1
  rw [Real.log_div hq.ne' (by norm_num)] at h2
  have h3 : Real.log 6 ≤ 11/6 := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hu)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num)
    (show 6 < 2*Real.pi by linarith [Real.pi_gt_three])) hp)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul hp.ne' (by positivity),
    Real.log_pow,show (8:ℝ)=2^3 by norm_num,show (16:ℝ)=2^4 by norm_num,
    Real.log_pow,Real.log_pow]
  rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h4 ⊢
  push_cast
  linarith

theorem start_pos {x : ℝ} (hx : 0 < x) (hu : x < 1/2) : 0 < startValue x := by
  have h := target_bound hu
  have hh := (add_le_add (Real.log_le_log h.1 h.2) (le_refl (Real.log 16))).trans_lt
    (thin_log (by linarith : 1 < 2-2*x) (by linarith))
  rw [start_affine,data_re hu]
  linarith

end NewtonGate

#print axioms NewtonGate.thin_log
#print axioms NewtonGate.start_pos
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def odds (j n d : ℕ) :=
    seriesRow 1 j (n+1) d / seriesRow 1 j (n+1) (d+1)

theorem odds_step {j n : ℕ} (hj : j ≤ n) (d : ℕ) :
    place (j+1) n (d+1) =
      (1 - odds j n d/((j:ℝ)+1)) * place j n (d+1) := by
  have h := (series_remove 1 (Nat.lt_succ_of_le hj)).2 d
  have hp := row_pos (Nat.lt_succ_of_le hj) (d+1)
  have h0 := row_pos (Nat.succ_pos n) (d+1)
  unfold place odds
  rw [eq_sub_iff_add_eq.mpr h.symm]
  field_simp

theorem odds_lower {a : ℝ} (ha : 0 < a) (hu : a < 1) {j n d : ℕ}
    (hj : j ≤ n) (hd : a/(1-a)+a+a*Real.log ((n:ℝ)+1) ≤ (d:ℝ)+1) :
    a ≤ odds j n d := by
  have h := tally_drop ha.le hu ((bill_le ha.le hu j (n+1)).trans
      ((bill_bound ha.le hu le_rfl).trans hd))
  rw [row_scale a,row_scale a,pow_succ,mul_assoc] at h
  exact (le_div_iff₀ (row_pos (Nat.lt_succ_of_le hj) _)).mpr
    ((mul_le_mul_iff_right₀ (pow_pos ha d)).mp h)

theorem odds_upper {b : ℝ} {j n d : ℕ} (hj : j ≤ n)
    (hd : (d:ℝ)+1 ≤ b*(Real.log (((n:ℝ)+1)+1)-Real.log ((j:ℝ)+1))) :
    odds j n d ≤ b := by
  have h := row_prev_bound j n d
  have hp := row_pos (Nat.lt_succ_of_le hj) (d+1)
  have hl : 0 < Real.log (((n:ℝ)+1)+1)-Real.log ((j:ℝ)+1) :=
    sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith [(Nat.cast_le.mpr hj : (j:ℝ) ≤ n)]))
  refine (div_le_iff₀ hp).mpr ((mul_le_mul_iff_right₀ hl).mp ?_)
  linarith [mul_le_mul_of_nonneg_right hd hp.le]

end NewtonGate

#print axioms NewtonGate.odds_step
#print axioms NewtonGate.odds_lower
#print axioms NewtonGate.odds_upper
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def pace (n d : ℕ) := ((d:ℝ)+1) / Real.log ((n:ℝ)+1)

theorem pace_log {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => Real.log ((n i:ℝ)+1)) atTop atTop := by
  refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono ?_
    (show Tendsto (fun i => (n i:ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop.comp hn))
  intro i
  exact le_add_of_nonneg_right zero_le_one

theorem pace_adj {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun i => pace (n i) (d i)) atTop (𝓝 c)) (K : ℝ) :
    Tendsto (fun i => ((d i:ℝ)+1+K)/Real.log ((n i:ℝ)+1)) atTop (𝓝 c) := by
  have h := hc.add ((pace_log hn).const_div_atTop K)
  rw [add_zero] at h
  simpa only [pace,add_div] using h

theorem odds_limit {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun i => pace (n i) (d i)) atTop (𝓝 c))
    (hp : 0 < c) (hu : c < 1) (j : ℕ) :
    Tendsto (fun i => odds j (n i) (d i)) atTop (𝓝 c) := by
  have hl := (pace_log hn).eventually_gt_atTop 0
  apply tendsto_order.mpr
  constructor
  · intro u hu'
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hu' hp)
    obtain ⟨h1,h2⟩ := max_lt_iff.mp ha
    filter_upwards [hl,hn.eventually_ge_atTop j,(pace_adj hn hc (-(a/(1-a)+a))).eventually
      (lt_mem_nhds ha')] with i hi hj hd
    rw [lt_div_iff₀ hi] at hd
    exact h1.trans_le (odds_lower h2 (ha'.trans hu) hj (by linarith))
  intro u hu'
  obtain ⟨b,hb,hb'⟩ := exists_between hu'
  filter_upwards [hl,hn.eventually_ge_atTop j,(pace_adj hn hc (b*Real.log ((j:ℝ)+1))).eventually
    (gt_mem_nhds hb)] with i hi hj hd
  rw [div_lt_iff₀ hi] at hd
  have h := Real.log_le_log (by positivity : 0 < (n i:ℝ)+1)
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  exact lt_of_le_of_lt (odds_upper hj (by
    linarith [mul_le_mul_of_nonneg_left h (hp.trans hb).le])) hb'

theorem place_limit {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun i => pace (n i) (d i)) atTop (𝓝 c))
    (hp : 0 < c) (hu : c < 1) (j : ℕ) :
    Tendsto (fun i => place j (n i) (d i+1)) atTop (𝓝 (rise j (1-c))) := by
  induction j with
  | zero => simp [place_first,rise]
  | succ j ih =>
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((odds_limit hn hc hp hu j).div_const ((j:ℝ)+1))
    rw [show rise (j+1) (1-c) = (1-c/((j:ℝ)+1))*rise j (1-c) by
      rw [rise_step]; field_simp; ring]
    refine (h.mul ih).congr' ?_
    filter_upwards [hn.eventually_ge_atTop j] with i hi
    exact (odds_step hi (d i)).symm

end NewtonGate

#print axioms NewtonGate.pace_log
#print axioms NewtonGate.pace_adj
#print axioms NewtonGate.odds_limit
#print axioms NewtonGate.place_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def reserveSum (v : ℕ → ℝ) (N : ℕ) :=
    ∑ j ∈ Finset.range N, edge j * v j

theorem reserve_step (v : ℕ → ℝ) (N : ℕ) :
    reserveSum v (N+1) = reserveSum v N + edge N * v N :=
  Finset.sum_range_succ _ _

theorem reserve_tail {v : ℕ → ℝ} (hv : Antitone v) (hv0 : ∀ j, 0 ≤ v j)
    {M N : ℕ} (hm : M ≤ N) {r L : ℝ}
    (h : ∀ j ≥ M, |rail (level 0) (1/2) j - L| ≤ r) :
    |reserveSum v N - reserveSum v M -
           (rail (level 0) (1/2) N - L) * v N| ≤ r*(2*v M-v N) := by
  induction N, hm using Nat.le_induction with
  | base =>
    rw [sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (hv0 _),
      show 2*v M - v M = v M by ring]
    exact mul_le_mul_of_nonneg_right (h M le_rfl) (hv0 _)
  | succ N hn ih =>
    let A := fun k => reserveSum v k - reserveSum v M -
        (rail (level 0) (1/2) k - L) * v k
    have he : A (N+1) = A N +
        (rail (level 0) (1/2) (N+1) - L)*(v N-v (N+1)) := by
      unfold A
      rw [reserve_step,rail_step,edge,half]
      ring
    change |A (N+1)| ≤ _
    rw [he]
    refine (abs_add_le _ _).trans ?_
    have hh := sub_nonneg.mpr (hv (Nat.le_succ N))
    rw [abs_mul,abs_of_nonneg hh]
    refine (add_le_add ih (mul_le_mul_of_nonneg_right
      (h (N+1) (Nat.le_succ_of_le hn)) hh)).trans_eq ?_
    ring

theorem reserve_error {v : ℕ → ℝ} (hv : Antitone v) (hv0 : ∀ j, 0 ≤ v j) (h1 : v 0 ≤ 1)
    {M N : ℕ} (hm : M ≤ N) {r L : ℝ} (hr : 0 ≤ r)
    (h : ∀ j ≥ M, |rail (level 0) (1/2) j - L| ≤ r) :
    |reserveSum v N - reserveSum v M| ≤ 2*r := by
  have hl := reserve_tail hv hv0 hm h
  have hu : |(rail (level 0) (1/2) N - L) * v N| ≤ r * v N := by
    rw [abs_mul,abs_of_nonneg (hv0 N)]
    exact mul_le_mul_of_nonneg_right (h N hm) (hv0 N)
  have hg := abs_sub_le (reserveSum v N - reserveSum v M)
    ((rail (level 0) (1/2) N - L)*v N) 0
  rw [sub_zero,sub_zero] at hg
  linarith [mul_le_mul_of_nonneg_left ((hv (Nat.zero_le M)).trans h1) hr]

theorem half_tail {r : ℝ} (hr : 0 < r) :
    ∃ M : ℕ, ∀ j ≥ M, |rail (level 0) (1/2) j - Real.log Real.pi| ≤ r := by
  have hh : Tendsto (rail (level 0) (1/2)) atTop (𝓝 (Real.log Real.pi)) :=
    (tendsto_add_atTop_iff_nat 1).mp rail_half_limit
  apply eventually_atTop.mp
  filter_upwards [Metric.tendsto_nhds.mp hh r hr] with j hj
  rw [Real.dist_eq] at hj
  exact hj.le

end NewtonGate

#print axioms NewtonGate.reserve_step
#print axioms NewtonGate.reserve_tail
#print axioms NewtonGate.reserve_error
#print axioms NewtonGate.half_tail
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

def biasRow (n d j : ℕ) := place j n (d+1) / half j

theorem bias_zero (n d : ℕ) : biasRow n d 0 = 1 := by
  simp [biasRow,place_first,half,rise]

theorem bias_nonneg (n d j : ℕ) : 0 ≤ biasRow n d j :=
  div_nonneg (place_nonneg j _ _) (half_pos j).le

theorem bias_anti {n d : ℕ} (h : (1/2:ℝ)*Real.log ((n:ℝ)+1)+3/2 ≤ (d:ℝ)+1) :
    Antitone (biasRow n d) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases le_or_gt j n with hh|hh
  · have hb := bill_bound (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1) (le_refl n)
    have hc := place_step (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (d:=d) (hb.trans (by linarith)) hh
    unfold biasRow
    rw [div_le_div_iff₀ (half_pos _) (half_pos _)]
    have he : half (j+1) = (1-1/2/((j:ℝ)+1))*half j := by
      rw [half_step]
      field_simp
      ring
    rw [he,mul_left_comm (place j n (d+1))]
    exact (mul_le_mul_of_nonneg_right hc (half_pos j).le).trans_eq (mul_assoc _ _ _)
  rw [biasRow,place_end (by omega : n < j+1),zero_div]
  exact bias_nonneg _ _ _

theorem reserve_bias (n d M : ℕ) :
    reserveSum (biasRow n d) M =
      ∑ j ∈ Finset.range M, level 0 j * place j n (d+1) := by
  refine sum_congr rfl fun j _ => ?_
  rw [edge,biasRow,mul_assoc,mul_div_cancel₀ _ (half_pos j).ne']

theorem bias_level {n d : ℕ} (h : 0 < reserveSum (biasRow n d) (n+1)) :
    0 < level (d+2) n := by
  rw [reserve_bias] at h
  have he : (∑ j ∈ Finset.range (n+1), level 0 j * place j n (d+1)) =
      ((n:ℝ)+1)*level (d+2) n / seriesRow 1 0 (n+1) (d+1) := by
    simp only [place,← mul_div_assoc,← Finset.sum_div,tally_zero,one_pow,one_mul]
  rw [he,lt_div_iff₀ (row_pos (Nat.succ_pos n) _),zero_mul] at h
  exact pos_of_mul_pos_right h (by positivity)

end NewtonGate

#print axioms NewtonGate.bias_zero
#print axioms NewtonGate.bias_nonneg
#print axioms NewtonGate.bias_anti
#print axioms NewtonGate.reserve_bias
#print axioms NewtonGate.bias_level
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem bias_limit_finite {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun i => pace (n i) (d i)) atTop (𝓝 c))
    (hp : 0 < c) (hu : c < 1) (M : ℕ) :
    Tendsto (fun i => reserveSum (biasRow (n i) (d i)) M) atTop
      (𝓝 (rail (level 0) (1-c) M)) := by
  simp only [reserve_bias,rail]
  exact tendsto_finsetSum _ fun j _ => (place_limit hn hc hp hu j).const_mul (level 0 j)

def centerValue (c : ℝ) :=
    if c = 1/2 then Real.log Real.pi else startValue (1-c)

theorem center_pos {c : ℝ} (hp : 1/2 ≤ c) (hu : c < 1) :
    0 < centerValue c := by
  unfold centerValue
  split
  · exact Real.log_pos (by linarith [Real.pi_gt_three])
  rename_i hneq
  have hc := lt_of_le_of_ne hp (Ne.symm hneq)
  exact start_pos (by linarith) (by linarith)

theorem center_limit {c : ℝ} (hp : 1/2 ≤ c) (hu : c < 1) :
    Tendsto (rail (level 0) (1-c)) atTop (𝓝 (centerValue c)) := by
  unfold centerValue
  split
  next h =>
    rw [h,show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact (tendsto_add_atTop_iff_nat 1).mp rail_half_limit
  rename_i hneq
  have hc := lt_of_le_of_ne hp (Ne.symm hneq)
  have h := level_sum (by linarith : 0 < 1-c) (by linarith) 0
  rw [pow_zero,div_one] at h
  exact h.tendsto_sum_nat

theorem bias_limit {n d : ℕ → ℕ} {c : ℝ} (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun i => pace (n i) (d i)) atTop (𝓝 c))
    (hp : 1/2 ≤ c) (hu : c < 1)
    (hd : ∀ i, (1/2:ℝ)*Real.log ((n i:ℝ)+1)+3/2 ≤ (d i:ℝ)+1) :
    Tendsto (fun i => reserveSum (biasRow (n i) (d i)) (n i+1)) atTop
      (𝓝 (centerValue c)) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have h1 : 0 < r/5 := by positivity
  obtain ⟨M,hM⟩ := half_tail h1
  obtain ⟨K,hK⟩ := ((eventually_ge_atTop M).and
    (Metric.tendsto_nhds.mp (center_limit hp hu) (r/5) h1)).exists
  have hh := bias_limit_finite hn hc (by linarith) hu K
  filter_upwards [hn.eventually_ge_atTop K,Metric.tendsto_nhds.mp hh (r/5) h1] with i hi hi'
  obtain ⟨hkm,hkl⟩ := hK
  rw [Real.dist_eq] at hi' hkl ⊢
  have he := reserve_error (bias_anti (hd i)) (bias_nonneg _ _) (bias_zero _ _).le
    (Nat.le_succ_of_le hi) h1.le (fun j hj => hM j (hkm.trans hj))
  rw [abs_lt] at hi' hkl ⊢
  rw [abs_le] at he
  constructor <;> linarith [hi'.1,hi'.2,hkl.1,hkl.2,he.1,he.2]

end NewtonGate

#print axioms NewtonGate.bias_limit_finite
#print axioms NewtonGate.center_pos
#print axioms NewtonGate.center_limit
#print axioms NewtonGate.bias_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Set Finset
open scoped Topology

namespace NewtonGate

theorem bad_pace {n d : ℕ} (hl : 9000000 ≤ Real.log ((n:ℝ)+1))
    (hd : (1/2:ℝ)*Real.log ((n:ℝ)+1)+3/2 ≤ (d:ℝ)+1)
    (hn : level (d+2) n < 0) :
    pace n d ∈ Icc (1/2:ℝ) (3999/4000) := by
  have hp : 0 < Real.log ((n:ℝ)+1) := by linarith
  have hu : (d:ℝ)+1 < (1999/2000:ℝ)*Real.log ((n:ℝ)+1) + 2001 := by
    by_contra! h
    have h1 : passes n (d+2) := better_pass (by push_cast; linarith)
    exact hn.not_ge ((passes_iff _ _).mp h1 n le_rfl)
  rw [pace,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem half_pace_eventual :
    ∃ M : ℕ, ∀ n ≥ M, ∀ d : ℕ,
      (1/2:ℝ)*Real.log ((n:ℝ)+1)+3/2 ≤ (d:ℝ)+1 → 0 ≤ level (d+2) n := by
  by_contra! h
  choose n hn d hd hb using h
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have he : ∀ᶠ i in atTop, pace (n i) (d i) ∈ Icc (1/2:ℝ) (3999/4000) := by
    filter_upwards [(pace_log ht).eventually_ge_atTop 9000000] with i hi
    exact bad_pace hi (hd i) (hb i)
  obtain ⟨c,hc,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  have hp : 1/2 ≤ c := hc.1
  have hu : c < 1 := lt_of_le_of_lt hc.2 (by norm_num)
  have hz := bias_limit (d := d ∘ φ) (ht.comp hφ.tendsto_atTop) hlim hp hu (fun i => hd (φ i))
  obtain ⟨i,hi⟩ := (hz.eventually (lt_mem_nhds (center_pos hp hu))).exists
  exact (hb (φ i)).not_ge (bias_level hi).le

theorem half_pace_pass :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, (1/2:ℝ)*Real.log ((N:ℝ)+1)+5/2 ≤ (d:ℝ) →
        passes N d := by
  obtain ⟨M,hM⟩ := half_pace_eventual
  obtain ⟨D,hD⟩ := passes_exist M
  filter_upwards [(pace_log tendsto_id).eventually_ge_atTop (2*(D:ℝ))] with N hn
  intro d hd
  change 2*(D:ℝ) ≤ Real.log ((N:ℝ)+1) at hn
  have hD' : D ≤ d := by
    exact_mod_cast (by linarith : (D:ℝ) ≤ d)
  have h2 : 2 ≤ d := by exact_mod_cast (by linarith : (2:ℝ) ≤ d)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_comm 2] at hD' hd ⊢
  push_cast at hd
  rw [passes_iff]
  intro n hn'
  rcases le_total M n with h|h
  · apply hM n h k
    have hl := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
      (add_le_add (Nat.cast_le.mpr hn') (le_refl (1:ℝ)))
    linarith
  exact (passes_iff _ _).mp (passes_mono hD hD') n h

#check half_pace_pass

end NewtonGate

#print axioms NewtonGate.bad_pace
#print axioms NewtonGate.half_pace_eventual
#print axioms NewtonGate.half_pace_pass
end RoundTwo
end
