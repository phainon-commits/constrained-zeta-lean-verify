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
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Algebra.BigOperators.Module
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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
open Complex Filter
open scoped Topology

def triad (f : ℝ → ℝ) (y : ℝ) := 3 * f 0 + 4 * f y + f (2*y)

def zlog (x t : ℝ) := Real.log ‖riemannZeta (line x t)‖

def primeLog (p : ℕ) (x t : ℝ) :=
  (-Complex.log (1 - (p:ℂ) ^ (-line x t))).re

theorem prime_log_sum {x : ℝ} (hx : 1 < x) (t : ℝ) :
    HasSum (fun p : Nat.Primes => primeLog p x t) (zlog x t) := by
  have hs : 1 < (line x t).re := by rwa [line_re]
  have he : Summable (fun p : Nat.Primes => (p:ℂ) ^ (-line x t)) :=
    ((summable_riemannZetaSummand hs).of_norm).subtype Nat.Prime
  rw [zlog, ← riemannZeta_eulerProduct_exp_log hs, norm_exp, Real.log_exp]
  exact hasSum_re he.clog_one_sub.neg.hasSum

theorem triad_sum {x : ℝ} (hx : 1 < x) (t : ℝ) :
    HasSum (fun p : Nat.Primes => triad (primeLog p x) t) (triad (zlog x) t) :=
  ((prime_log_sum hx 0).mul_left 3 |>.add ((prime_log_sum hx t).mul_left 4)).add
    (prime_log_sum hx (2*t))

theorem phase_identity (z : ℂ) (hz : ‖z‖ = 1) :
    3 + 4*z.re + (z^2).re = 2 * (z.re + 1)^2 := by
  have h := sq_norm_sub_sq_re z
  rw [hz] at h
  rw [sq, mul_re]
  nlinarith

theorem local_triad_series {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun n : ℕ => a^n * (2*((z^n).re + 1)^2) / (n:ℝ))
      (3 * (-Complex.log (1 - (a:ℂ))).re +
       4 * (-Complex.log (1 - (a:ℂ) * z)).re +
       (-Complex.log (1 - (a:ℂ) * z^2)).re) := by
  have hu : ‖(a:ℂ)‖ < 1 := by rwa [norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have h1 : ‖(a:ℂ) * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have h2 : ‖(a:ℂ) * z^2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have h := ((hasSum_re (hasSum_taylorSeries_neg_log hu)).mul_left 3 |>.add
    ((hasSum_re (hasSum_taylorSeries_neg_log h1)).mul_left 4)).add
    (hasSum_re (hasSum_taylorSeries_neg_log h2))
  refine h.congr_fun (fun n => ?_)
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rw [← pow_mul z 2 n, Nat.mul_comm 2 n, pow_mul, ← phase_identity (z^n)
    (by rw [norm_pow, hz, one_pow])]
  ring

def primePhase (p : ℕ) (y : ℝ) := (p:ℂ) ^ (-((y:ℂ)*I))

theorem primePhase_one {p : ℕ} (hp : p.Prime) (y : ℝ) : ‖primePhase p y‖ = 1 := by
  rw [primePhase, norm_natCast_cpow_of_pos hp.pos]
  simp [mul_re]

theorem primePhase_sq {p : ℕ} (hp : p.Prime) (y : ℝ) :
    primePhase p (2*y) = primePhase p y ^ 2 := by
  rw [primePhase, primePhase, sq, ← cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  congr 1
  push_cast
  ring

theorem prime_line_factor {p : ℕ} (hp : p.Prime) (x y : ℝ) :
    (p:ℂ) ^ (-line x y) = (((p:ℝ)^(-x):ℝ):ℂ) * primePhase p y := by
  rw [line, neg_add, cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero), primePhase,
    ofReal_cpow (Nat.cast_nonneg _), ofReal_neg, ofReal_natCast]

theorem prime_triad_hasSum {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    HasSum (fun n : ℕ => ((p:ℝ)^(-x))^n * (2*((primePhase p t ^ n).re + 1)^2) / (n:ℝ))
      (triad (primeLog p x) t) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have ha : (p:ℝ)^(-x) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith)
  have he : primePhase p 0 = 1 := by simp [primePhase]
  unfold triad primeLog
  rw [prime_line_factor hp, prime_line_factor hp x t, prime_line_factor hp x (2*t),
    he, mul_one, primePhase_sq hp]
  exact local_triad_series (by positivity) ha (primePhase_one hp t)

theorem triad_antitone {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (t : ℝ) :
    triad (zlog y) t ≤ triad (zlog x) t := by
  refine hasSum_le (fun p => ?_) (triad_sum (hx.trans_le hxy) t) (triad_sum hx t)
  refine hasSum_le (fun n => ?_) (prime_triad_hasSum p.prop (hx.trans_le hxy) t)
    (prime_triad_hasSum p.prop hx t)
  have hp : 1 ≤ ((p:ℕ):ℝ) := Nat.one_le_cast.mpr p.prop.pos
  have hpow := Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hxy)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow n) (by positivity))
    (Nat.cast_nonneg _)

#print axioms local_triad_series
#print axioms triad_antitone
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ComplexConjugate Set Metric

structure DiskGood (f : ℂ → ℂ) (U : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (closedBall 0 (3/2))
  bound : ∀ z : ℂ, ‖z‖ ≤ 3/2 → ‖f z‖ ≤ U
  free : ∀ z : ℂ, ‖z‖ ≤ 3/2 → -1 < z.re → f z ≠ 0

def diskRemove (f : ℂ → ℂ) (w z : ℂ) :=
  (((3/2:ℝ):ℂ)^2 - conj w * z) / ((3/2:ℝ):ℂ) * dslope f w z

theorem diskRemove_eq {f : ℂ → ℂ} {w z : ℂ} (hw : f w = 0) (hne : z ≠ w) :
    diskRemove f w z = canonicalFactor (3/2) w z * f z := by
  rw [diskRemove, dslope_of_ne f hne, slope_def_field, hw, sub_zero, canonicalFactor_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem DiskGood.center {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U) : f 0 ≠ 0 :=
  h.free 0 (by norm_num) (by norm_num)

theorem DiskGood.pos {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U) : 0 < U :=
  (norm_pos_iff.mpr h.center).trans_le (h.bound 0 (by norm_num))

theorem DiskGood.remove {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    {w : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4) :
    DiskGood (diskRemove f w) U := by
  have hw' : w ∈ ball (0:ℂ) (3/2) := mem_ball_zero_iff.mpr (by linarith)
  have hd : DifferentiableOn ℂ (diskRemove f w) (closedBall 0 (3/2)) := by
    have hs := (differentiableOn_dslope
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hw') ball_subset_closedBall)).mpr h.diff
    unfold diskRemove
    exact DifferentiableOn.mul (by fun_prop) hs
  constructor
  · exact hd
  · intro z hz
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.diffContOnCl_ball subset_rfl) ?_ ?_
    · intro u hu
      have hu' : u ∈ sphere (0:ℂ) (3/2) := frontier_ball_subset_sphere hu
      have hn := mem_sphere_zero_iff_norm.mp hu'
      have hne : u ≠ w := by rintro rfl; linarith
      rw [diskRemove_eq hw hne, norm_mul, norm_canonicalFactor_eval_circle_eq_one hw' hu', one_mul]
      exact h.bound u hn.le
    · rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
      exact mem_closedBall_zero_iff.mpr hz
  · intro z hz hs
    have hn := h.free z hz hs
    have hne : z ≠ w := by rintro rfl; contradiction
    rw [diskRemove_eq hw hne]
    exact mul_ne_zero (canonicalFactor_ne_zero hw' (mem_closedBall_zero_iff.mpr hz) hne) hn

theorem DiskGood.center_gain {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    {w : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4) :
    (6/5:ℝ) * ‖f 0‖ ≤ ‖diskRemove f w 0‖ := by
  have hw0 : w ≠ 0 := by rintro rfl; exact h.center hw
  rw [diskRemove_eq hw hw0.symm, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_pow,
    norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have hp := norm_pos_iff.mpr hw0
  rw [le_div_iff₀ (by positivity)]
  linarith

def diskCost (f : ℂ → ℂ) (U : ℝ) := Real.log U - Real.log ‖f 0‖

theorem DiskGood.cost_nonneg {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U) :
    0 ≤ diskCost f U :=
  sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr h.center) (h.bound 0 (by norm_num)))

theorem DiskGood.cost_drop {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    {w : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4) :
    diskCost (diskRemove f w) U + 1/6 ≤ diskCost f U := by
  have hp := norm_pos_iff.mpr h.center
  have he := Real.log_le_log (by positivity) (h.center_gain hw hr)
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (6/5:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  unfold diskCost
  linarith

#print axioms diskRemove_eq
#print axioms DiskGood.remove
#print axioms DiskGood.cost_drop
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ComplexConjugate Metric Set

def logGap (f : ℂ → ℂ) (x y : ℂ) := Real.log ‖f x‖ - Real.log ‖f y‖

def refNum (w z : ℂ) := ((3/2:ℝ):ℂ)^2 - conj w * z

theorem refNum_lower {w z : ℂ} (hw : ‖w‖ < 5/4) (hz : ‖z‖ ≤ 1) :
    1 ≤ ‖refNum w z‖ := by
  have h := norm_sub_norm_le (((3/2:ℝ):ℂ)^2) (conj w * z)
  rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 3/2),
    norm_mul, norm_conj] at h
  unfold refNum
  linarith [mul_le_of_le_one_right (norm_nonneg w) hz]

theorem refNum_log {w x y : ℂ} (hw : ‖w‖ < 5/4) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Real.log ‖refNum w y‖ - Real.log ‖refNum w x‖ ≤ 2 * ‖y-x‖ := by
  have hp := zero_lt_one.trans_le (refNum_lower hw hx)
  have hq := zero_lt_one.trans_le (refNum_lower hw hy)
  have hn := norm_sub_norm_le (refNum w y) (refNum w x)
  have he : refNum w y - refNum w x = -(conj w * (y-x)) := by unfold refNum; ring
  rw [he, norm_neg, norm_mul, norm_conj] at hn
  rw [← Real.log_div hq.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  have hmul := mul_le_mul_of_nonneg_right (refNum_lower hw hx) (norm_nonneg (y-x))
  linarith [norm_nonneg (y-x), mul_le_mul_of_nonneg_right hw.le (norm_nonneg (y-x))]

theorem log_remove_at {f : ℂ → ℂ} {w z : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4)
    (hz : ‖z‖ ≤ 1) (hn : f z ≠ 0) :
    Real.log ‖diskRemove f w z‖ = Real.log ‖f z‖ + Real.log ‖refNum w z‖ -
      Real.log (3/2) - Real.log ‖z-w‖ := by
  have hne : z ≠ w := by rintro rfl; contradiction
  have hp := zero_lt_one.trans_le (refNum_lower hr hz)
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [diskRemove_eq hw hne, canonicalFactor_apply, norm_mul, norm_div, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  change Real.log (‖refNum w z‖ / (3/2 * ‖z-w‖) * ‖f z‖) = _
  rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hn),
    Real.log_div hp.ne' (by positivity), Real.log_mul (by norm_num) hq.ne']
  ring

theorem remove_gap {f : ℂ → ℂ} {w x y : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hx' : f x ≠ 0) (hy' : f y ≠ 0) :
    logGap f x y + (Real.log ‖y-w‖ - Real.log ‖x-w‖) ≤
    logGap (diskRemove f w) x y + 2 * ‖y-x‖ := by
  unfold logGap
  rw [log_remove_at hw hr hx hx', log_remove_at hw hr hy hy']
  linarith [refNum_log hr hx hy]

theorem DiskGood.gap_free {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    (hn : ∀ z : ℂ, ‖z‖ < 5/4 → f z ≠ 0)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hd : ‖y-x‖ < 1/8) :
    logGap f x y ≤ 300 * ‖y-x‖ * (diskCost f U + 1) := by
  let M := diskCost f U + 1
  have hm : 0 < M := by unfold M; linarith [h.cost_nonneg]
  have hdif := h.diff.mono (show ball (0:ℂ) (5/4) ⊆ closedBall 0 (3/2) from
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖f z‖) (ball (0:ℂ) (5/4)) :=
    fun z hz => (hdif.analyticOnNhd isOpen_ball z hz).harmonicAt_log_norm
      (hn z (mem_ball_zero_iff.mp hz))
  obtain ⟨F,hF,he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have he' (z) (hz : ‖z‖ < 5/4) : (F z).re = Real.log ‖f z‖ :=
    he (mem_ball_zero_iff.mpr hz)
  let g (z : ℂ) := F z - F 0
  have hg : DifferentiableOn ℂ g (ball 0 (5/4)) :=
    hF.differentiableOn.sub (differentiableOn_const _)
  have hu : MapsTo g (ball (0:ℂ) (5/4)) {z : ℂ | z.re ≤ M} := by
    intro z hz
    have hzr := mem_ball_zero_iff.mp hz
    change (F z - F 0).re ≤ _
    rw [sub_re, he' z hzr, he' 0 (by norm_num)]
    have hlog := Real.log_le_log (norm_pos_iff.mpr (hn z hzr)) (h.bound z (by linarith))
    unfold M diskCost
    linarith
  have hb (z : ℂ) (hz : ‖z‖ ≤ 9/8) : ‖g z‖ ≤ 18*M := by
    have hz' : ‖z‖ < 5/4 := by linarith
    have hd' := borelCaratheodory_zero hm hg hu (by norm_num)
      (mem_ball_zero_iff.mpr hz') (sub_self _)
    refine hd'.trans ((div_le_iff₀ (sub_pos.mpr hz')).mpr ?_)
    linarith [mul_le_mul_of_nonneg_left hz hm.le]
  have hxs (z : ℂ) (hz : z ∈ ball x (1/8)) : ‖z‖ ≤ 9/8 := by
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z x]
  have hxg : ball x (1/8) ⊆ ball (0:ℂ) (5/4) :=
    fun z hz => mem_ball_zero_iff.mpr (by linarith [hxs z hz])
  have hmaps : MapsTo g (ball x (1/8)) (closedBall (g x) (36*M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z (hxs z hz), hb x (by linarith)])
  have ht := dist_le_div_mul_dist_of_mapsTo_ball (hg.mono hxg) hmaps
    (show y ∈ ball x (1/8) by rwa [mem_ball, dist_eq_norm])
  rw [dist_eq_norm, dist_eq_norm] at ht
  have ha := (abs_le.mp ((abs_re_le_norm (g y - g x)).trans ht)).1
  unfold g at ha
  rw [sub_re, sub_re, sub_re, he' x (by linarith), he' y (by linarith)] at ha
  change logGap f x y ≤ 300 * ‖y-x‖ * M
  unfold logGap
  linarith [mul_nonneg hm.le (norm_nonneg (y-x))]

#print axioms remove_gap
#print axioms DiskGood.gap_free
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric

structure DiskPair (x y : ℂ) : Prop where
  lx : -1 < x.re
  ly : -1 < y.re
  hx : ‖x‖ ≤ 1
  hy : ‖y‖ ≤ 1
  small : ‖y-x‖ < 1/8
  farther : ∀ w : ℂ, w.re ≤ -1 → ‖x-w‖ ≤ ‖y-w‖

theorem DiskGood.gap_step {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    {x y : ℂ} (p : DiskPair x y) {w : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4)
    (ih : logGap (diskRemove f w) x y ≤
      300 * ‖y-x‖ * (diskCost (diskRemove f w) U + 1)) :
    logGap f x y + (Real.log ‖y-w‖ - Real.log ‖x-w‖) ≤
      300 * ‖y-x‖ * (diskCost f U + 1) := by
  have hx := h.free x (by linarith [p.hx]) p.lx
  have hy := h.free y (by linarith [p.hy]) p.ly
  have hc := mul_le_mul_of_nonneg_left (h.cost_drop hw hr) (norm_nonneg (y-x))
  linarith only [remove_gap hw hr p.hx p.hy hx hy, ih, hc, norm_nonneg (y-x)]

theorem DiskGood.gap {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    {x y : ℂ} (p : DiskPair x y) :
    logGap f x y ≤ 300 * ‖y-x‖ * (diskCost f U + 1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (6*diskCost f U)
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith [h.cost_nonneg]
  | succ n ih =>
    by_cases h0 : ∀ w : ℂ, ‖w‖ < 5/4 → f w ≠ 0
    · exact h.gap_free h0 p.hx p.hy p.small
    push Not at h0
    obtain ⟨w,hr,hw⟩ := h0
    have hwr : w.re ≤ -1 := le_of_not_gt fun hl => h.free w (by linarith) hl hw
    have hd : 6*diskCost (diskRemove f w) U < n := by
      rw [Nat.cast_succ] at hn
      linarith [h.cost_drop hw hr]
    have hg := h.gap_step p hw hr (ih (h.remove hw hr) hd)
    have hne : x ≠ w := by rintro rfl; linarith [p.lx]
    have hl := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (p.farther w hwr)
    linarith only [hl,hg]

theorem DiskGood.gap_root {f : ℂ → ℂ} {U : ℝ} (h : DiskGood f U)
    {x y : ℂ} (p : DiskPair x y) {w : ℂ} (hw : f w = 0) (hr : ‖w‖ < 5/4) :
    logGap f x y + (Real.log ‖y-w‖ - Real.log ‖x-w‖) ≤
      300 * ‖y-x‖ * (diskCost f U + 1) :=
  h.gap_step p hw hr ((h.remove hw hr).gap p)

def slide (a : ℝ) : ℂ := ↑(a-1)

theorem slide_re (a : ℝ) : (slide a).re = a-1 := rfl

theorem slide_sub (a b : ℝ) : ‖slide a - slide b‖ = |a-b| := by
  rw [slide, slide, ← ofReal_sub, sub_sub_sub_cancel_right, norm_real, Real.norm_eq_abs]

theorem slide_norm {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : ‖slide a‖ ≤ 1 := by
  rw [slide, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : a-1 ≤ 0)]
  linarith

theorem slide_pair {a : ℝ} (ha : 0 < a) (ha' : a < 1/8) :
    DiskPair (slide a) (slide (2*a)) := by
  constructor
  · rw [slide_re]; linarith
  · rw [slide_re]; linarith
  · exact slide_norm ha (by linarith)
  · exact slide_norm (by positivity) (by linarith)
  · rw [slide_sub, show 2*a-a = a by ring, abs_of_pos ha]; exact ha'
  · intro w hw
    rw [Complex.norm_def, Complex.norm_def, normSq_apply, normSq_apply]
    apply Real.sqrt_le_sqrt
    simp only [slide, sub_re, ofReal_re, sub_im, ofReal_im]
    nlinarith [mul_nonneg ha.le (by linarith : 0 ≤ -1-w.re)]

theorem slide_root_gain {a β : ℝ} (ha : 0 < a) (hb : 1-a/8 ≤ β) (hb' : β ≤ 1) :
    Real.log (9/5) ≤
    Real.log ‖slide (2*a) - slide (β-1)‖ - Real.log ‖slide a - slide (β-1)‖ := by
  rw [slide_sub, slide_sub, abs_of_pos (by linarith : 0 < 2*a-(β-1)),
      abs_of_pos (by linarith : 0 < a-(β-1)), ← Real.log_div (by linarith) (by linarith)]
  exact Real.log_le_log (by norm_num) ((le_div_iff₀ (by linarith)).mpr (by linarith))

#print axioms DiskGood.gap
#print axioms DiskGood.gap_root
#print axioms slide_pair
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric

def translatedZ (t : ℝ) (z : ℂ) := regularZeta (line 2 t + z)
def diskMax (T : ℝ) := (100 * dirMajor 2) * (1 + T)^2
def logMax (T : ℝ) := Real.log (diskMax T) + Real.log (dirMajor 2) + 1
def shiftGap (a t : ℝ) := logGap (translatedZ t) (slide a) (slide (2*a))

theorem zeta_disk_good {t T : ℝ} (ht : |t| ≤ T) :
    DiskGood (translatedZ t) (diskMax T) := by
  have hreal (z : ℂ) (hz : ‖z‖ ≤ 3/2) : 1/2 ≤ (line 2 t + z).re := by
    rw [add_re, line_re]
    linarith [(abs_le.mp (abs_re_le_norm z)).1]
  constructor
  · intro z hz
    have hp : 0 < (line 2 t + z).re := by
      linarith [hreal z (mem_closedBall_zero_iff.mp hz)]
    exact ((regularZeta_diff (ne_zero_of_re_pos hp)).comp z
      (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
  · intro z hz
    have hu := zeta_disk_upper (line_re 2 t) (by linarith : ‖z‖ < 2) (hreal z hz)
    rw [line_im] at hu
    refine hu.trans ?_
    have hd := dirMajor_pos 2
    unfold diskMax stripBase
    gcongr
  · intro z _ hz
    exact regularZeta_ne_line (by rw [add_re, line_re]; linarith)

theorem diskMax_one {T : ℝ} (hT : 0 ≤ T) : 1 ≤ diskMax T := by
  unfold diskMax
  exact one_le_mul_of_one_le_of_one_le (by linarith [dirMajor_one 2])
    (one_le_pow₀ (by linarith))

theorem logMax_one {T : ℝ} (hT : 0 ≤ T) : 1 ≤ logMax T := by
  unfold logMax
  linarith [Real.log_nonneg (diskMax_one hT), Real.log_nonneg (dirMajor_one 2)]

theorem disk_cost_le {t T : ℝ} (ht : |t| ≤ T) :
    diskCost (translatedZ t) (diskMax T) + 1 ≤ logMax T := by
  have hc : 1 ≤ dirMajor 2 * ‖translatedZ t 0‖ := by
    rw [translatedZ, add_zero]
    exact regularZeta_center (line_re 2 t)
  have hl := Real.log_nonneg hc
  rw [Real.log_mul (dirMajor_pos _).ne' (norm_ne_zero_iff.mpr (zeta_disk_good ht).center)] at hl
  unfold diskCost logMax
  linarith

theorem slide_point (a t : ℝ) : line 2 t + slide a = line (1+a) t := by
  unfold line slide
  push_cast
  ring

theorem shiftGap_le {a t T : ℝ} (ha : 0 < a) (ha' : a < 1/8) (ht : |t| ≤ T) :
    shiftGap a t ≤ 300*a*logMax T := by
  have he := (zeta_disk_good ht).gap (slide_pair ha ha')
  rw [slide_sub, show 2*a-a = a by ring, abs_of_pos ha] at he
  exact he.trans (mul_le_mul_of_nonneg_left (disk_cost_le ht) (by positivity))

theorem shiftGap_root {a β t T : ℝ} (ha : 0 < a) (ha' : a < 1/8)
    (ht : |t| ≤ T) (hb : 1-a/8 ≤ β) (hb' : β ≤ 1) (hz : regularZeta (line β t) = 0) :
    shiftGap a t + Real.log (9/5) ≤ 300*a*logMax T := by
  have hw : translatedZ t (slide (β-1)) = 0 := by
    rw [translatedZ, slide_point, show 1+(β-1)=β by ring, hz]
  have hr : ‖slide (β-1)‖ < 5/4 := by
    rw [slide, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hg := (zeta_disk_good ht).gap_root (slide_pair ha ha') hw hr
  rw [slide_sub (2*a) a, show 2*a-a = a by ring, abs_of_pos ha] at hg
  exact (add_le_add le_rfl (slide_root_gain ha hb hb')).trans
    (hg.trans (mul_le_mul_of_nonneg_left (disk_cost_le ht) (by positivity)))

#print axioms zeta_disk_good
#print axioms shiftGap_root
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex

def poleGap (a t : ℝ) := Real.log ‖line a t‖ - Real.log ‖line (2*a) t‖

theorem zlog_shift {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.log ‖translatedZ t (slide a)‖ = Real.log ‖line a t‖ + zlog (1+a) t := by
  have hs : 1 < (line (1+a) t).re := by rw [line_re]; linarith
  have h1 : line (1+a) t ≠ 1 := by intro he; rw [he, one_re] at hs; exact lt_irrefl _ hs
  have he : line (1+a) t - 1 = line a t := by unfold line; push_cast; ring
  have hp : 0 < (line a t).re := by rwa [line_re]
  rw [translatedZ, slide_point, regularZeta_eq (ne_zero_of_one_lt_re hs) h1, he, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (ne_zero_of_re_pos hp))
      (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs.le))]
  rfl

theorem shiftGap_eq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    shiftGap a t = poleGap a t + zlog (1+a) t - zlog (1+2*a) t := by
  rw [shiftGap, logGap, zlog_shift ha, zlog_shift (by positivity), poleGap]
  ring

theorem poleGap_zero {a : ℝ} (ha : 0 < a) : poleGap a 0 = -Real.log 2 := by
  have he (x : ℝ) (hx : 0 < x) : ‖line x 0‖ = x := by
    simp [line, abs_of_pos hx]
  rw [poleGap, he a ha, he (2*a) (by positivity), Real.log_mul (by norm_num) ha.ne']
  ring

theorem poleGap_lower {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : r ≤ |t|) :
    -(a/r) ≤ poleGap a t := by
  have hl : r ≤ ‖line a t‖ := ht.trans (by simpa only [line_im] using abs_im_le_norm (line a t))
  have hl' : r ≤ ‖line (2*a) t‖ :=
    ht.trans (by simpa only [line_im] using abs_im_le_norm (line (2*a) t))
  have hp := hr.trans_le hl
  have hq := hr.trans_le hl'
  have hn := norm_sub_norm_le (line (2*a) t) (line a t)
  have he : line (2*a) t - line a t = (a:ℂ) := by unfold line; push_cast; ring
  rw [he, norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hh
  have he' : ‖line (2*a) t‖ / ‖line a t‖ - 1 ≤ a/r := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    have hm := mul_le_mul_of_nonneg_left hl (div_pos ha hr).le
    rw [div_mul_cancel₀ _ hr.ne'] at hm
    linarith
  unfold poleGap
  linarith

def gapMargin := 4 * Real.log (9/5) - 3 * Real.log 2

theorem gapMargin_pos : 0 < gapMargin := by
  have hl := Real.log_lt_log (by norm_num) (by norm_num : (2:ℝ)^3 < (9/5:ℝ)^4)
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  unfold gapMargin
  linarith

theorem triad_lower {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : r ≤ |t|) :
    -(3 * Real.log 2 + 5 * (a/r)) ≤ triad (shiftGap a) t := by
  have he := triad_antitone (by linarith : 1 < 1+a) (by linarith : 1+a ≤ 1+2*a) t
  have h2 : r ≤ |2*t| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  unfold triad at he ⊢
  rw [shiftGap_eq ha, shiftGap_eq ha, shiftGap_eq ha, poleGap_zero ha]
  linarith only [he, poleGap_lower ha hr ht, poleGap_lower ha hr h2]

theorem margin_le_of_root {a r t β T : ℝ} (ha : 0 < a) (ha' : a < 1/8)
    (hr : 0 < r) (ht : r ≤ |t|) (hT : |2*t| ≤ T)
    (hb : 1-a/8 ≤ β) (hb' : β ≤ 1) (hz : regularZeta (line β t) = 0) :
    gapMargin ≤ a * logMax T * (2400 + 5/r) := by
  have ht' := hT
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht'
  have h0 : |(0:ℝ)| ≤ T := by rw [abs_zero]; linarith
  have hg := shiftGap_root ha ha' (by linarith : |t| ≤ T) hb hb' hz
  have hu := triad_lower ha hr ht
  unfold triad at hu
  have hs := logMax_one ((abs_nonneg _).trans hT)
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ a*(5/r) by positivity)
  unfold gapMargin
  rw [show 5*(a/r) = a*(5/r) by ring] at hu
  linarith only [he,hu,hg,shiftGap_le ha ha' h0,shiftGap_le ha ha' hT]

#print axioms triad_lower
#print axioms margin_le_of_root
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Filter Topology

def logSize (T : ℝ) := logMax (2*(T+1))
def width (c T : ℝ) := c / logSize T

def InZone (c : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T+1 → 1-width c T/8 ≤ s.re → regularZeta s ≠ 0

theorem logSize_one {T : ℝ} (hT : 0 ≤ T) : 1 ≤ logSize T :=
  logMax_one (by linarith)

theorem width_pos {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) : 0 < width c T :=
  div_pos hc (zero_lt_one.trans_le (logSize_one hT))

theorem width_le {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) : width c T ≤ c :=
  div_le_self hc.le (logSize_one hT)

theorem regularZeta_local :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, |s.im| < r → 1-r ≤ s.re → regularZeta s ≠ 0 := by
  have hu : ∀ᶠ s : ℂ in 𝓝 1, regularZeta s ≠ 0 :=
    (regularZeta_diff one_ne_zero).continuousAt.eventually_ne
      (regularZeta_ne_line (by simp))
  obtain ⟨δ, hd, h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ/3, by positivity, fun s hs hr => ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact regularZeta_ne_line h1
  apply h
  rw [mem_ball, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [sub_re, sub_im, one_re, one_im, sub_zero, abs_of_nonpos (by linarith : s.re-1 ≤ 0)]
  linarith

theorem exists_log_zone : ∃ c : ℝ, 0 < c ∧ c < 1/8 ∧ InZone c := by
  obtain ⟨r, hr, hloc⟩ := regularZeta_local
  have hd : 0 < 2400 + 5/r := by positivity
  obtain ⟨c, hc, h⟩ := exists_between
    (lt_min (lt_min hr (by norm_num : (0:ℝ) < 1/8)) (div_pos gapMargin_pos hd))
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ hd] at h
  refine ⟨c, hc, h.1.2, fun T hT s hs hb => ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact regularZeta_ne_line h1
  have ha := width_pos hT hc
  have ha' := width_le hT hc
  by_cases ht : |s.im| < r
  · exact hloc s ht (by linarith [h.1.1])
  intro hz
  have he : line s.re s.im = s := Complex.ext (line_re _ _) (line_im _ _)
  have h2 : |2*s.im| ≤ 2*(T+1) := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hm := margin_le_of_root ha (ha'.trans_lt h.1.2) hr (le_of_not_gt ht) h2 hb
    (le_of_not_ge h1) (by rw [he, hz])
  change gapMargin ≤ (c / logSize T) * logSize T * (2400 + 5/r) at hm
  rw [div_mul_cancel₀ _ (zero_lt_one.trans_le (logSize_one hT)).ne'] at hm
  exact h.2.not_ge hm

def sizeConst := Real.log (100 * dirMajor 2) + Real.log (dirMajor 2) + 2 * Real.log 3 + 3

theorem sizeConst_ge : 3 ≤ sizeConst := by
  unfold sizeConst
  linarith [Real.log_nonneg (by linarith [dirMajor_one 2] : 1 ≤ 100 * dirMajor 2),
    Real.log_nonneg (dirMajor_one 2), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]

theorem logSize_upper {T : ℝ} (hT : 0 ≤ T) :
    logSize T ≤ sizeConst * (1 + Real.log (1+T)) := by
  have hd := dirMajor_pos 2
  have h1 : 0 < 1+T := by positivity
  have h2 : 0 < 1+2*(T+1) := by positivity
  have hu := Real.log_le_log h2 (by linarith : 1+2*(T+1) ≤ 3*(1+T))
  rw [Real.log_mul (by norm_num) h1.ne'] at hu
  have hp := mul_le_mul_of_nonneg_right sizeConst_ge
    (Real.log_nonneg (by linarith : 1 ≤ 1+T))
  unfold logSize logMax diskMax
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num
  unfold sizeConst at hp ⊢
  linarith [Real.log_nonneg (by linarith : 1 ≤ 1+T)]

theorem logSize_linear {T : ℝ} (hT : 0 ≤ T) :
    logSize T ≤ sizeConst * (1+T) := by
  refine (logSize_upper hT).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [sizeConst_ge]))
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+T)]

#print axioms exists_log_zone
#print axioms logSize_upper
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius

theorem dirMajor_eq {x : ℝ} (hx : 1 < x) :
    dirMajor x = 1 + ‖riemannZeta x‖ := by
  have he : ((∑' n : ℕ, ‖LSeries.term 1 (x:ℂ) n‖ : ℝ) : ℂ) = riemannZeta x := by
    rw [Complex.ofReal_tsum, ← LSeries_one_eq_riemannZeta (by simpa using hx : 1 < (x:ℂ).re)]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.norm_term_eq, if_neg hn, Pi.one_apply, norm_one, ofReal_re,
      ofReal_div, ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast, LSeries.term_of_ne_zero hn, Pi.one_apply]
  rw [dirMajor, ← he, norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]

theorem dirMajor_near_one {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    dirMajor (1+a) * a ≤ 28 := by
  have h : 1 < ((1+a:ℝ):ℂ).re := by rw [ofReal_re]; linarith
  have h1 : ((1+a:ℝ):ℂ) ≠ 1 := by intro he; rw [he, one_re] at h; exact lt_irrefl _ h
  have he : ((1+a:ℝ):ℂ) - 1 = a := by push_cast; ring
  have hu := regularZeta_bound (by linarith : 1/2 ≤ ((1+a:ℝ):ℂ).re)
  rw [regularZeta_eq (ne_zero_of_one_lt_re h) h1, norm_mul, he, norm_real, Real.norm_eq_abs,
    abs_of_pos ha, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1+a)] at hu
  rw [dirMajor_eq (by linarith)]
  nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_left ha' ha.le]

theorem near_center_lower {w : ℂ} {a U : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hw : w.re = 1+a) (hU : 0 < U) (hu : 28 ≤ U * a^2) :
    1 ≤ U * ‖regularZeta w‖ := by
  have hs : 1 < w.re := by linarith
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  have hm : ‖LSeries ↗μ w‖ ≤ dirMajor (1+a) := by
    apply bounded_dir_series (by linarith) hw.ge
    intro n
    norm_cast
    exact abs_moebius_le_one
  have h1 : w ≠ 1 := by intro he'; rw [he', one_re] at hs; exact lt_irrefl _ hs
  have h2 : a ≤ ‖w-1‖ := by
    have h := re_le_norm (w-1)
    rw [sub_re, one_re, hw] at h
    linarith
  have hh : dirMajor (1+a) ≤ U * a := by
    apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc, ← sq]
    exact (dirMajor_near_one ha ha').trans hu
  rw [regularZeta_eq (ne_zero_of_one_lt_re hs) h1, norm_mul, ← mul_assoc]
  calc
    1 = ‖LSeries ↗μ w‖ * ‖riemannZeta w‖ := by rw [mul_comm, ← norm_mul, he, norm_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm.trans (hh.trans
      (mul_le_mul_of_nonneg_left h2 hU.le))) (norm_nonneg _)

theorem Lright_far_major {s : ℂ} {a : ℝ} (ha : 0 < a) (hs : 1+a ≤ s.re) :
    ‖Lright s‖ ≤ dirMajor (1+a) := by
  let f (n : ℕ) : ℂ := (liouville n : ℂ)
  have hc0 : f 0 = 0 := by simp [f]
  have hc (n : ℕ) : ‖f n‖ ≤ 1 := by
    unfold f
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact liouville_abs _
  have he : Lsum s = LSeries f s := by
    unfold Lsum LSeries
    refine tsum_congr fun i => ?_
    rw [LSeries.term_def₀ hc0, Complex.cpow_neg, one_div, mul_comm]
  rw [Lright_eq (by linarith), he]
  exact bounded_dir_series (by linarith) hs f hc

def zoneConst (c : ℝ) := 100 + 28 * (sizeConst / c)^2
def zoneU (c T : ℝ) := zoneConst c * (1+T)^2

theorem zoneConst_large (c : ℝ) : 100 ≤ zoneConst c := by
  unfold zoneConst
  linarith [sq_nonneg (sizeConst / c)]

theorem zoneU_large (c : ℝ) {T : ℝ} (hT : 0 ≤ T) : 1 < zoneU c T := by
  unfold zoneU
  have h1 := zoneConst_large c
  have h2 : 1 ≤ (1+T)^2 := one_le_pow₀ (by linarith)
  linarith [le_mul_of_one_le_right (by linarith : 0 ≤ zoneConst c) h2]

theorem zoneU_lower {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    28 ≤ zoneU c T * width c T ^ 2 := by
  have h0 := zero_lt_one.trans_le (logSize_one hT)
  have h : 1 ≤ (sizeConst/c) * (1+T) * width c T := by
    rw [width, ← mul_div_assoc, le_div_iff₀ h0, one_mul]
    rw [mul_right_comm (sizeConst/c) (1+T) c, div_mul_cancel₀ _ hc.ne']
    exact logSize_linear hT
  calc
    (28:ℝ) ≤ 28 * ((sizeConst/c) * (1+T) * width c T)^2 :=
      le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h)
    _ = (28 * (sizeConst/c)^2) * (1+T)^2 * width c T^2 := by ring
    _ ≤ _ := by unfold zoneU zoneConst; gcongr; linarith

#print axioms dirMajor_near_one
#print axioms near_center_lower
#print axioms zoneU_lower
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Set

def leftEdge (c T : ℝ) := 1 - width c T/20

theorem edge_lt {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) : leftEdge c T < 1 := by
  unfold leftEdge
  linarith [width_pos hT hc]

structure WideAt (c T : ℝ) : Prop where
  small : width c T < 1/8
  free : ∀ s : ℂ, |s.im| ≤ T+1 → 1-width c T/8 ≤ s.re → regularZeta s ≠ 0

structure Band (c : ℝ) where
  L : ℝ
  hL : 0 ≤ L
  valid : ∀ T : ℝ, L ≤ T → WideAt c T

variable {c : ℝ}

def Band.cut (W : Band c) (T : ℝ) := max W.L T
def Band.edge (W : Band c) (T : ℝ) := leftEdge c (W.cut T)

theorem Band.nonneg (W : Band c) (T : ℝ) : 0 ≤ W.cut T :=
  W.hL.trans (le_max_left _ _)

theorem Band.wide (W : Band c) (T : ℝ) : WideAt c (W.cut T) :=
  W.valid _ (le_max_left _ _)

theorem Band.edge_eq (W : Band c) {T : ℝ} (hl : W.L ≤ T) :
    W.edge T = leftEdge c T := by
  rw [Band.edge,Band.cut,max_eq_right hl]

theorem edge_gt {T : ℝ} (hw : WideAt c T) : 3/4 < leftEdge c T := by
  unfold leftEdge
  linarith [hw.small]

theorem Band.edge_gt (W : Band c) (T : ℝ) : 3/4 < W.edge T :=
  RoundTwo.edge_gt (W.wide T)

theorem Band.edge_lt (W : Band c) (hc : 0 < c) (T : ℝ) : W.edge T < 1 :=
  RoundTwo.edge_lt hc (W.nonneg T)

theorem zone_inv {c T : ℝ} (hc : 0 < c) (hwz : WideAt c T)
    (hT : 0 ≤ T) {s : ℂ} (hs : |s.im| ≤ T) (hl : leftEdge c T ≤ s.re)
    (hr : s.re ≤ 1 + width c T) :
    ‖(regularZeta s)⁻¹‖ ≤ zoneConst c ^ 85 * (1+T)^170 := by
  let a := width c T
  have ha : 0 < a := width_pos hT hc
  have ha' : a < 1/8 := hwz.small
  let R := 11*a/10
  have hR : 0 < R := by unfold R; positivity
  let w : ℂ := ⟨1+a, s.im⟩
  let z := s-w
  have hw : w.re = 1+a := rfl
  have ht : w.im = s.im := rfl
  have hze : z = ((s.re - (1+a) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, w]
  have hz : ‖z‖ ≤ 21*a/20 := by
    change 1-a/20 ≤ s.re at hl
    rw [hze, norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith
  have hlow (u : ℂ) (h : u ∈ ball (0:ℂ) R) : 1-a/8 ≤ (w+u).re := by
    have hn := mem_ball_zero_iff.mp h
    unfold R at hn
    rw [add_re, hw]
    linarith [(abs_le.mp (abs_re_le_norm u)).1]
  have hup (u : ℂ) (h : u ∈ ball (0:ℂ) R) : |(w+u).im| ≤ T+1 := by
    have hn := mem_ball_zero_iff.mp h
    unfold R at hn
    rw [add_im, ht]
    exact (abs_add_le _ _).trans (by linarith [abs_im_le_norm u])
  let f := fun u : ℂ => regularZeta (w+u)
  have hdif : DifferentiableOn ℂ f (ball 0 R) := by
    intro u h
    have h0 : 0 < (w+u).re := by linarith [hlow u h]
    exact ((regularZeta_diff (ne_zero_of_re_pos h0)).comp u
      (differentiableAt_const w |>.add differentiableAt_id)).differentiableWithinAt
  have hbound (u : ℂ) (h : u ∈ ball (0:ℂ) R) : ‖f u‖ ≤ zoneU c T := by
    have hn := mem_ball_zero_iff.mp h
    unfold R at hn
    have hw' := strip_norm (s := w) (by linarith) (by linarith)
    unfold stripBase at hw'
    rw [ht] at hw'
    have hg : 1 + ‖w+u‖ ≤ 5 * (1+T) := by linarith [norm_add_le w u]
    calc
      _ ≤ 3 * (1 + ‖w+u‖)^2 := regularZeta_bound (by linarith [hlow u h] : 1/2 ≤ (w+u).re)
      _ ≤ 3 * (5 * (1+T))^2 := by gcongr
      _ = 75 * (1+T)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [zoneConst_large c] : 75 ≤ zoneConst c)
        (sq_nonneg _)
  have hU := zoneU_large c hT
  have hcen : 1 ≤ zoneU c T * ‖f 0‖ := by
    unfold f
    rw [add_zero]
    exact near_center_lower ha (by linarith) hw (zero_lt_one.trans hU) (zoneU_lower hc hT)
  have he := disk_inv_bound hR hU hdif
    (fun u h => hwz.free _ (hup u h) (hlow u h)) hbound hcen
    (z := z) (by unfold R; linarith) 84 (by norm_num; unfold R; linarith)
  unfold f zoneU at he
  rw [show w+z = s by unfold z; ring, mul_pow, ← pow_mul] at he
  exact he

theorem Lright_diff_at {s : ℂ} (hs : 1/2 < s.re) (hnz : regularZeta s ≠ 0) :
    DifferentiableAt ℂ Lright s := by
  have hn : 2*s ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [two_mul, add_re, one_re] at hh
    linarith
  have h0 := ne_zero_of_re_pos (by linarith : 0 < s.re)
  exact (((differentiableAt_riemannZeta hn).comp s (differentiableAt_id.const_mul 2)).mul
    (differentiableAt_id.sub_const 1)).div (regularZeta_diff h0) hnz

theorem zone_diff {c T : ℝ} (hc : 0 < c) (hwz : WideAt c T)
    (hT : 0 ≤ T) {s : ℂ} (hs : |s.im| ≤ T) (hl : leftEdge c T ≤ s.re) :
    DifferentiableAt ℂ Lright s := by
  apply Lright_diff_at (by linarith [edge_gt hwz])
  unfold leftEdge at hl
  exact hwz.free s (by linarith) (by linarith [width_pos hT hc])

def zoneL (c : ℝ) := dirMajor (3/2) * 3 * zoneConst c ^ 85 + zoneConst c

theorem zoneL_pos (c : ℝ) : 0 < zoneL c := by
  have hh : 0 < zoneConst c := by linarith [zoneConst_large c]
  have hh' := dirMajor_pos (3/2)
  unfold zoneL
  positivity

theorem zone_bound {c T : ℝ} (hc : 0 < c) (hwz : WideAt c T)
    (hT : 0 ≤ T) {s : ℂ} (hs : |s.im| ≤ T) (hl : leftEdge c T ≤ s.re) (hr : s.re ≤ 2) :
    ‖Lright s‖ ≤ zoneL c * (1+T)^171 := by
  have hp : 0 < zoneConst c := by linarith [zoneConst_large c]
  have hu := dirMajor_pos (3/2)
  have he := edge_gt hwz
  rcases le_total s.re (1 + width c T) with h|h
  · have hz : ‖riemannZeta (2*s)‖ ≤ dirMajor (3/2) :=
      zeta_major (by linarith) (by rw [two_mul s, add_re]; linarith)
    have hs' : ‖s-1‖ ≤ 3 * (1+T) := by
      have hn := norm_sub_le s (1:ℂ)
      rw [norm_one] at hn
      have hm := strip_norm (by linarith : 0 ≤ s.re) hr
      unfold stripBase at hm
      linarith
    rw [Lright, div_eq_mul_inv, norm_mul, norm_mul]
    calc
      _ ≤ dirMajor (3/2) * (3 * (1+T)) * (zoneConst c ^ 85 * (1+T)^170) := by
        gcongr
        exact zone_inv hc hwz hT hs hl h
      _ = (dirMajor (3/2) * 3 * zoneConst c ^ 85) * (1+T)^171 := by
        rw [show (171:ℕ) = 170+1 by rfl, pow_succ (1+T) 170]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) (by positivity)
  · have ha := width_pos hT hc
    have ha' : width c T ≤ 1 := by linarith [hwz.small]
    have hh : dirMajor (1+width c T) ≤ zoneU c T := by
      apply le_of_mul_le_mul_right _ ha
      exact (dirMajor_near_one ha ha').trans ((zoneU_lower hc hT).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (zero_lt_one.trans (zoneU_large c hT)).le))
    refine (Lright_far_major ha h).trans (hh.trans ?_)
    unfold zoneU zoneL
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+T) (by norm_num : 2 ≤ 171))
      (by positivity) (by positivity)

#print axioms zone_inv
#print axioms zone_diff
#print axioms zone_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset

theorem smoothK_step (d : ℕ) (s : ℂ) :
    ‖smoothK (d+1) s‖ = ((d:ℝ)+1) / ‖s + ((d:ℂ)+1)‖ * ‖smoothK d s‖ := by
  rw [smoothK, smoothK, smoothDen, smoothDen, prod_range_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add_one, norm_div, norm_div, norm_mul, norm_mul,
    show (d:ℂ)+1 = ((d+1:ℕ):ℂ) by simp, norm_natCast (d+1)]
  simp only [Nat.cast_add_one]
  ring

theorem smoothK_anti {s : ℂ} (hs : 0 < s.re) : Antitone (fun d => ‖smoothK d s‖) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [smoothK_step]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have hp := re_le_norm (s + ((d:ℂ)+1))
  rw [add_re, add_re, natCast_re, one_re] at hp
  exact (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) d])).mpr (by linarith)

theorem smoothK_two {s : ℂ} (hs : 1/2 ≤ s.re) (d : ℕ) : ‖smoothK d s‖ ≤ 2 := by
  refine (smoothK_anti (by linarith : 0 < s.re) (Nat.zero_le d)).trans ?_
  have h := hs.trans (re_le_norm s)
  simp only [smoothK, smoothDen, zero_add, prod_range_one, Nat.cast_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, norm_div, norm_one]
  rw [div_le_iff₀ (by linarith : 0 < ‖s‖)]
  linarith

theorem smoothK_gain {s : ℂ} (k l : ℕ)
    (ht : 2*((k:ℝ)+l) ≤ |s.im|) :
    ‖smoothK (k+l) s‖ ≤ (1/2:ℝ)^l * ‖smoothK k s‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ] at ht
    have hn := abs_im_le_norm (s + (((k+l:ℕ):ℂ)+1))
    rw [add_im, add_im, natCast_im, one_im, add_zero, add_zero] at hn
    have hp : 0 < ‖s + (((k+l:ℕ):ℂ)+1)‖ := by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
    have hh : (((k+l:ℕ):ℝ)+1) / ‖s + (((k+l:ℕ):ℂ)+1)‖ ≤ 1/2 := by
      rw [div_le_iff₀ hp, Nat.cast_add]
      linarith
    rw [← Nat.add_assoc, smoothK_step, pow_succ', mul_assoc]
    exact mul_le_mul hh (ih (by linarith)) (norm_nonneg _) (by norm_num)

theorem smoothK_tail {s : ℂ} (hs : 0 < s.re) {k l d : ℕ}
    (hd : k+l ≤ d) (ht : 2*((k:ℝ)+l) ≤ |s.im|) :
    ‖smoothK d s‖ ≤ (1/2:ℝ)^l * ‖smoothK k s‖ :=
  (smoothK_anti hs hd).trans (smoothK_gain k l ht)

theorem ris_gain {s : ℂ} {k l d : ℕ} (N : ℝ)
    (h : ‖smoothK d s‖ ≤ (1/2:ℝ)^l * ‖smoothK k s‖) :
    ‖risIntegrand d N s‖ ≤ (1/2:ℝ)^l * ‖risIntegrand k N s‖ := by
  simp only [risIntegrand, norm_mul]
  calc
    _ ≤ ‖(N:ℂ)^s‖ * ((1/2:ℝ)^l * ‖smoothK k s‖ * ‖Lright s‖) := by gcongr
    _ = _ := by ring

#print axioms smoothK_two
#print axioms smoothK_tail
#print axioms ris_gain
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set MeasureTheory
open scoped Interval

def tailMass := ∫ t : ℝ, (1+t^2)⁻¹

theorem tailMass_nonneg : 0 ≤ tailMass :=
  integral_nonneg fun _ => by positivity

theorem set_tail_bound {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ∈ S, ‖f t‖ ≤ C * (1+t^2)⁻¹) :
    ‖∫ t in S, f t‖ ≤ C * tailMass := by
  have hi := integrable_inv_one_add_sq.const_mul C
  unfold tailMass
  rw [← integral_const_mul]
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun t => by
      change 0 ≤ C * (1+t^2)⁻¹
      positivity))
  filter_upwards [ae_restrict_mem hS] with t ht using hb t ht

theorem rect_bound {f : ℂ → ℂ} {a T C : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hi : Integrable (fun t : ℝ => f (line 1 t)))
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ 1 → |z.im| ≤ T → DifferentiableAt ℂ f z)
    (hv : ∀ t : ℝ, |t| ≤ T → ‖f (line a t)‖ ≤ C * (1+t^2)⁻¹)
    (hh : ∀ z : ℂ, a ≤ z.re → z.re ≤ 1 → |z.im| = T → ‖f z‖ ≤ C)
    (ht : ∀ t : ℝ, T ≤ |t| → ‖f (line 1 t)‖ ≤ C * (1+t^2)⁻¹) :
    ‖∫ t : ℝ, f (line 1 t)‖ ≤ (2*tailMass + 2) * C := by
  have hT' : -T ≤ T := by linarith
  have hv' : ‖∫ t in -T..T, f (line a t)‖ ≤ C * tailMass := by
    rw [intervalIntegral.integral_of_le hT']
    exact set_tail_bound measurableSet_Ioc hC fun t h => hv t (abs_le.mpr ⟨h.1.le,h.2⟩)
  have he' (v : ℝ) (hv : |v| = T) : ‖∫ x in a..1, f (line x v)‖ ≤ C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun x hx => ?_)).trans ?_
    · rw [uIoc_of_le ha'] at hx
      exact hh _ (by rw [line_re]; exact hx.1.le) (by rw [line_re]; exact hx.2)
        (by rw [line_im]; exact hv)
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1-a)]
      exact mul_le_of_le_one_right hC (by linarith)
  have hb := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨1,T⟩ (by
    intro z hz
    have hzr : z.re ∈ [[a,(1:ℝ)]] := hz.1
    have hzi : z.im ∈ [[-T,T]] := hz.2
    rw [uIcc_of_le ha'] at hzr
    rw [uIcc_of_le hT'] at hzi
    exact (hd z hzr.1 hzr.2 (abs_le.mpr hzi)).differentiableWithinAt)
  simp only [smul_eq_mul] at hb
  let U := (∫ x in a..1, f (line x (-T))) - ∫ x in a..1, f (line x T)
  have hU : ‖U‖ ≤ 2*C := by
    refine (norm_sub_le _ _).trans ?_
    linarith [he' (-T) (by rw [abs_neg, abs_of_nonneg hT]), he' T (abs_of_nonneg hT)]
  have hk : I * (∫ t in -T..T, f (line 1 t)) =
      I * (∫ t in -T..T, f (line a t)) - U := by
    change U + I * (∫ t in -T..T, f (line 1 t)) - I * (∫ t in -T..T, f (line a t)) = 0 at hb
    exact eq_sub_of_add_eq' (sub_eq_zero.mp hb)
  have hk' := (congrArg norm hk).le.trans (norm_sub_le _ _)
  rw [norm_mul, norm_I, one_mul, norm_mul, norm_I, one_mul,
    intervalIntegral.integral_of_le hT'] at hk'
  have ht' : ‖∫ t in (Ioc (-T) T)ᶜ, f (line 1 t)‖ ≤ C * tailMass := by
    refine set_tail_bound measurableSet_Ioc.compl hC fun t h => ht t ?_
    by_contra! he
    exact h ⟨(abs_lt.mp he).1,(abs_lt.mp he).2.le⟩
  rw [← integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hi]
  refine (norm_add_le _ _).trans ?_
  linarith only [hk',ht',hv',hU]

#print axioms rect_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory

theorem edge_mono {c t T : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hT : t ≤ T) :
    leftEdge c t ≤ leftEdge c T := by
  have hp := dirMajor_pos 2
  have hm : logSize t ≤ logSize T := by
    unfold logSize logMax diskMax
    gcongr
  have hw : width c T ≤ width c t := div_le_div_of_nonneg_left hc.le
    (zero_lt_one.trans_le (logSize_one ht)) hm
  unfold leftEdge
  linarith

def bandL {c : ℝ} (W : Band c) := zoneL c*(1+W.L)^171

theorem bandL_pos {c : ℝ} (W : Band c) : 0 < bandL W :=
  mul_pos (zoneL_pos _) (pow_pos (by linarith [W.hL]) _)

theorem zone_point {c T : ℝ} (hc : 0 < c) (W : Band c)
    {s : ℂ} (hs : |s.im| ≤ T) (hl : W.edge T ≤ s.re) (hr : s.re ≤ 2) :
    ‖Lright s‖ ≤ bandL W * stripBase s.im ^ 171 := by
  have he : leftEdge c (W.cut |s.im|) ≤ s.re :=
    (edge_mono hc (W.nonneg _) (max_le_max le_rfl hs)).trans hl
  have h0 := W.hL
  have h1 : 1+W.cut |s.im| ≤ (1+W.L)*(1+|s.im|) := by
    have hh : W.cut |s.im| ≤ W.L+|s.im| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left h0)
    linarith [mul_nonneg h0 (abs_nonneg s.im)]
  refine (zone_bound hc (W.wide |s.im|) (W.nonneg |s.im|) (le_max_right _ _) he hr).trans ?_
  unfold bandL stripBase
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [W.nonneg |s.im|]) h1 171)
    (zoneL_pos c).le

theorem zone_ris_diff {c T N : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 0 < N) (d : ℕ) {s : ℂ} (hs : |s.im| ≤ T) (hl : W.edge T ≤ s.re) :
    DifferentiableAt ℂ (risIntegrand d N) s := by
  have hp : 0 < s.re := by linarith [W.edge_gt T]
  exact (differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hN.ne'))).mul
    ((smoothK_diff d hp).mul (zone_diff hc (W.wide T) (W.nonneg T)
      (hs.trans (le_max_right _ _)) hl))

def zoneScale {c : ℝ} (W : Band c) := smoothC 172 * bandL W

theorem zoneScale_pos {c : ℝ} (W : Band c) : 0 < zoneScale W :=
  mul_pos (smoothC_pos _) (bandL_pos _)

theorem zone_ris_bound {c T σ N : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) {d l : ℕ} (hd : 172+l ≤ d) {s : ℂ} (hs : |s.im| ≤ T)
    (hl : W.edge T ≤ s.re) (hr : s.re ≤ σ) (hu : σ ≤ 2)
    (ht : l = 0 ∨ 2*(172+(l:ℝ)) ≤ |s.im|) :
    ‖risIntegrand d N s‖ ≤ ((1/2:ℝ)^l * N^σ * zoneScale W) * (1+s.im^2)⁻¹ := by
  have hp : 1/2 ≤ s.re := by linarith [W.edge_gt T]
  have hp' : 0 < s.re := by linarith
  have hg : ‖smoothK d s‖ ≤ (1/2:ℝ)^l * ‖smoothK 172 s‖ := by
    rcases ht with h|h
    · subst l
      rw [pow_zero, one_mul]
      exact smoothK_anti hp' hd
    · exact smoothK_tail hp' hd (by simpa using h)
  have h := ris_bound hN hp hr (zone_point hc W hs hl (hr.trans hu))
  refine (ris_gain N hg).trans ?_
  unfold zoneScale
  simp only [mul_assoc] at h ⊢
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem zone_right_line {c σ N : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) {d : ℕ} (hd : 172 ≤ d)
    {s : ℂ} (hl : 1 ≤ s.re) (hr : s.re ≤ σ) (hu : σ ≤ 2) :
    ‖risIntegrand d N s‖ ≤ (N^σ * zoneScale W) * (1+s.im^2)⁻¹ := by
  simpa only [pow_zero, one_mul] using
    zone_ris_bound hc W hN (d := d) (l := 0) hd (s := s) (T := |s.im|) le_rfl
      ((W.edge_lt hc |s.im|).le.trans hl) hr hu (.inl rfl)

theorem zone_line_int {c N : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) {d : ℕ} (hd : 172 ≤ d) :
    Integrable (fun t : ℝ => risIntegrand d N (line 1 t)) := by
  refine line_int (C := N^(1:ℝ) * zoneScale W) (fun z h => ?_) (fun z h => ?_)
  · exact zone_ris_diff hc W (zero_lt_one.trans_le hN) d (s := z) le_rfl
      ((W.edge_lt hc |z.im|).le.trans h.ge)
  · exact zone_right_line hc W hN hd h.ge h.le (by norm_num)

theorem zone_line {c N : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) {d : ℕ} (hd : 172 ≤ d) :
    risSum d N = (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, risIntegrand d N (line 1 t)) := by
  have hv : (∫ t : ℝ, risIntegrand d N (line 2 t)) =
      (∫ t : ℝ, risIntegrand d N (line 1 t)) := by
    refine vertical_shift (C := N^(2:ℝ) * zoneScale W) (by norm_num : (1:ℝ) ≤ 2)
      (fun z ha _ => ?_) (fun z ha hb => zone_right_line hc W hN hd ha hb le_rfl)
    exact zone_ris_diff hc W (zero_lt_one.trans_le hN) d (s := z) le_rfl
      ((W.edge_lt hc |z.im|).le.trans ha)
  rw [risSum_integral (by omega : 0 < d) (zero_lt_one.trans_le hN), hv]

#print axioms zone_ris_bound
#print axioms zone_line
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory

def zoneFactor {c : ℝ} (W : Band c) := ‖(1 / (2 * Real.pi) : ℝ)‖ * (2*tailMass + 2) * zoneScale W

theorem zoneFactor_pos {c : ℝ} (W : Band c) : 0 < zoneFactor W := by
  have h := tailMass_nonneg
  have hp : 0 < (1 / (2 * Real.pi) : ℝ) := one_div_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  exact mul_pos (mul_pos (norm_pos_iff.mpr hp.ne') (by linarith)) (zoneScale_pos W)

theorem zone_tail {c N T X : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) {d l : ℕ} (hd : 172+l ≤ d) (hT : 2*(172+(l:ℝ)) ≤ T)
    (hX : (1/2:ℝ)^l * N ≤ X) {s : ℂ} (ht : T ≤ |s.im|)
    (hs : W.edge |s.im| ≤ s.re) (hr : s.re ≤ 1) :
    ‖risIntegrand d N s‖ ≤ X * zoneScale W * (1+s.im^2)⁻¹ := by
  have h := zone_ris_bound hc W hN hd le_rfl hs hr (by norm_num) (Or.inr (hT.trans ht))
  rw [Real.rpow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hX (zoneScale_pos W).le) (by positivity))

theorem zone_sum {c N T X : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) {d l : ℕ} (hd : 172+l ≤ d) (hT : 2*(172+(l:ℝ)) ≤ T)
    (hP : N ^ W.edge T ≤ X) (hQ : (1/2:ℝ)^l * N ≤ X) :
    ‖risSum d N‖ ≤ zoneFactor W * X := by
  have hT' : 0 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hN' := zero_lt_one.trans_le hN
  have hX : 0 ≤ X := (by positivity : 0 ≤ N ^ W.edge T).trans hP
  have hA := (W.edge_lt hc T).le
  have hC := mul_nonneg hX (zoneScale_pos W).le
  have hL : 172 ≤ d := by omega
  have hv (t : ℝ) (ht : |t| ≤ T) :
      ‖risIntegrand d N (line (W.edge T) t)‖ ≤ X * zoneScale W * (1+t^2)⁻¹ := by
    have he := line_re (W.edge T) t
    have h := zone_ris_bound hc W hN (l := 0) (d := d) hL
      (T := T) (s := line (W.edge T) t) (by rwa [line_im]) he.ge he.le
      (by linarith) (.inl rfl)
    rw [line_im, pow_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP (zoneScale_pos W).le) (by positivity))
  have hh (z : ℂ) (hl : W.edge T ≤ z.re) (hr : z.re ≤ 1) (ht : |z.im| = T) :
      ‖risIntegrand d N z‖ ≤ X * zoneScale W := by
    have h := zone_tail hc W hN hd hT hQ ht.ge (by rwa [ht]) hr
    exact h.trans (mul_le_of_le_one_right hC
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z.im])))
  have ht (t : ℝ) (h : T ≤ |t|) :
      ‖risIntegrand d N (line 1 t)‖ ≤ X * zoneScale W * (1+t^2)⁻¹ := by
    have he := line_re 1 t
    simpa only [line_im] using zone_tail hc W hN hd hT hQ (s := line 1 t)
      (by rwa [line_im]) ((W.edge_lt hc |(line 1 t).im|).le.trans he.ge) he.le
  have hb := rect_bound (by linarith [W.edge_gt T] : 0 ≤ W.edge T)
    hA hT' hC (zone_line_int hc W hN hL)
    (fun z ha _ hb => zone_ris_diff hc W hN' _ hb ha) hv hh ht
  rw [zone_line hc W hN hL, norm_smul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  unfold zoneFactor
  ac_rfl

#check zone_sum
#print axioms zone_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo

def zoneRate (c x : ℝ) := Real.exp (-(x * Real.log 2 * width c x / 20))

theorem zoneRate_pos (c x : ℝ) : 0 < zoneRate c x := Real.exp_pos _

theorem dyadic_log {h : ℕ} {N : ℝ} (hN : (2:ℝ)^h ≤ N) :
    (h:ℝ)*Real.log 2 ≤ Real.log N := by
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hN

theorem zoneRate_edge {c : ℝ} (hc : 0 < c) {h : ℕ} {N : ℝ} (hN : (2:ℝ)^h ≤ N) :
    N ^ leftEdge c h ≤ N * zoneRate c h := by
  have hp : 0 < N := (by positivity : 0 < (2:ℝ)^h).trans_le hN
  have hq := zoneRate_pos c h
  have hm := mul_le_mul_of_nonneg_right (dyadic_log hN) (width_pos (Nat.cast_nonneg h) hc).le
  rw [← Real.log_le_log_iff (by positivity) (mul_pos hp hq), Real.log_rpow hp,
    Real.log_mul hp.ne' hq.ne', zoneRate, Real.log_exp, leftEdge]
  linarith

theorem zoneRate_lower {c : ℝ} (hc : 0 < c) {h : ℕ} (hw : WideAt c h)
    {N : ℝ} (hN : (2:ℝ)^h ≤ N) :
    1 ≤ N * zoneRate c h := by
  have h1 : 1 ≤ N := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hN
  exact (Real.one_le_rpow h1 (by linarith [edge_gt hw] : 0 ≤ leftEdge c h)).trans
    (zoneRate_edge hc hN)

theorem zoneRate_tail {c : ℝ} {h l : ℕ} (hw : WideAt c h) (hl : h ≤ 20*l) :
    (1/2:ℝ)^l ≤ zoneRate c h := by
  have hn := Nat.cast_nonneg (α := ℝ) h
  have he := show width c h ≤ 1 by linarith [hw.small]
  have hh : (h:ℝ) ≤ 20*(l:ℝ) := by exact_mod_cast hl
  have h' := mul_le_of_le_one_right hn he
  have hm := mul_le_mul_of_nonneg_right (h'.trans hh) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [← Real.log_le_log_iff (by positivity) (zoneRate_pos _ _), Real.log_pow, one_div,
    Real.log_inv, zoneRate, Real.log_exp]
  linarith

theorem zone_ris_dyadic {c : ℝ} (hc : 0 < c) (W : Band c)
    {d : ℕ} (hL : W.L ≤ ((d+1:ℕ):ℝ)) (hd : 688 ≤ d+1) {N : ℝ} (hN : (2:ℝ)^(d+1) ≤ N) :
    ‖risSum d N‖ ≤ zoneFactor W * (N * zoneRate c (d+1:ℕ)) := by
  let l := (d+1)/4
  have h1 : 1 ≤ N := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hN
  have h2 : 2*(172+l) ≤ d+1 := by unfold l; omega
  have h3 : 2*(172+(l:ℝ)) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast h2
  refine zone_sum hc W h1 (by unfold l; omega) h3 ?_ ?_
  · rw [W.edge_eq hL]
    exact zoneRate_edge hc hN
  rw [mul_comm N]
  exact mul_le_mul_of_nonneg_right (zoneRate_tail (W.valid _ hL) (by unfold l; omega)) (by linarith)

#print axioms zoneRate_edge
#print axioms zone_ris_dyadic
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck

theorem base_factorial_lower (h n : ℕ) :
    ((n:ℝ)+1)^h ≤ (h.factorial:ℝ) * baseRow h n := by
  induction h with
  | zero => simp [baseRow, rows]
  | succ h ih =>
    rw [base_factorial_step, pow_succ]
    have hp := baseRow_pos h n
    exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by positivity) (by positivity)

theorem rising_bound {N : ℝ} (hN : 0 < N) (d : ℕ) (hd : (d:ℝ)^2 ≤ N) :
    (N+d)^d ≤ Real.exp 1 * N^d := by
  have he : (N+(d:ℝ)) / N ≤ 1 + (d:ℝ) / N := by
    rw [add_div, div_self hN.ne']
  have hl := Real.log_le_sub_one_of_pos (show 0 < (N+(d:ℝ)) / N by positivity)
  rw [Real.log_div (by positivity) hN.ne'] at hl
  have hm : (d:ℝ) * ((d:ℝ)/N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hN, one_mul, ← sq]
    exact hd
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left (show Real.log (N+d) - Real.log N ≤ (d:ℝ)/N by
    linarith) (Nat.cast_nonneg (α := ℝ) d)]

theorem row_via_ris {d n : ℕ} (hd : 0 < d) (hD : (d:ℝ)^2 ≤ (n:ℝ)+1)
    {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ ((n:ℝ)+1)*R)
    (he : ‖risSum d ((n:ℝ)+1)‖ ≤ A * (((n:ℝ)+1)*R)) :
    |rows (d+1) liouvilleSeq n| ≤
      ((Real.exp 1 + A) * ((d:ℝ)+1)^2 * R) * baseRow (d+1) n := by
  let N := (n:ℝ)+1
  have hp : 0 < N := by unfold N; positivity
  have hr : 0 < R := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hp.le
  have hP : |powerRow d n| ≤ A * (N*R) * N^d := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← ris_power hd, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have hE : |(d.factorial:ℝ) * rows (d+1) liouvilleSeq n| ≤
      ((Real.exp 1 + A) * ((d:ℝ)+1) * R) * N^(d+1) := by
    have h1 := (rows_power_error d n).trans
      (mul_le_mul_of_nonneg_left (rising_bound hp d hD) (Nat.cast_nonneg d))
    have h2 : (d:ℝ) * (Real.exp 1 * N^d) ≤
        ((d:ℝ)+1) * (Real.exp 1 * N^d) * (N*R) := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ N*R from hR))
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : A * (N*R) * N^d ≤ A * (N*R) * N^d * ((d:ℝ)+1) :=
      le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    rw [pow_succ]
    linarith only [abs_sub_abs_le_abs_sub ((d.factorial:ℝ) * rows (d+1) liouvilleSeq n)
      (powerRow d n),h1,h2,hP,h3]
  have hh : N^(d+1) ≤ ((d+1).factorial:ℝ) * baseRow (d+1) n :=
    base_factorial_lower _ _
  have hbound := hE.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial)] at hbound
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos d) : 0 < (d.factorial:ℝ))
  exact hbound.trans_eq (by ring)

def zoneOuter {c : ℝ} (W : Band c) := Real.exp 1 + zoneFactor W

theorem zoneOuter_pos {c : ℝ} (W : Band c) : 0 < zoneOuter W :=
  add_pos (Real.exp_pos _) (zoneFactor_pos W)

theorem zone_rows {c : ℝ} (hc : 0 < c) (W : Band c)
    {h N : ℕ} (hL : W.L ≤ h) (hh : 688 ≤ h) (hN : 2^h ≤ N) :
    |(D h N : ℝ) / (B h N : ℝ)| ≤ zoneOuter W * (h:ℝ)^2 * zoneRate c h := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hN' : (2:ℝ)^(d+1) ≤ (n:ℝ)+1 := by exact_mod_cast hN
  have hD : (d:ℝ)^2 ≤ (n:ℝ)+1 := by
    have h1 := square_le_two_pow (d+1) (by omega)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le.mpr (Nat.le_succ d)) 2).trans
      (h1.trans hN')
  rw [D_cast, B_cast, abs_div, abs_of_pos (baseRow_pos _ _), div_le_iff₀ (baseRow_pos _ _)]
  have hb := row_via_ris (d := d) (n := n) (by omega) hD
    (zoneFactor_pos W) (zoneRate_lower hc (W.valid _ hL) hN') (zone_ris_dyadic hc W hL hh hN')
  simpa only [zoneOuter, Nat.cast_succ] using hb

#print axioms row_via_ris
#print axioms zone_rows
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

def logRateConst (c : ℝ) := c * Real.log 2 / (80 * sizeConst)

theorem logRateConst_pos {c : ℝ} (hc : 0 < c) : 0 < logRateConst c := by
  have h : 0 < sizeConst := by linarith [sizeConst_ge]
  exact div_pos (mul_pos hc (Real.log_pos (by norm_num))) (by positivity)

theorem logSize_refine {x : ℝ} (hx : 1 ≤ x) :
    logSize x ≤ 2 * sizeConst * (1 + Real.log x) := by
  have hp := zero_lt_one.trans_le hx
  have h := Real.log_le_log (by positivity) (by linarith : 1+x ≤ 2*x)
  rw [Real.log_mul (by norm_num) hp.ne'] at h
  have h' : 1 + Real.log (1+x) ≤ 2*(1+Real.log x) := by
    linarith [Real.log_nonneg hx, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (logSize_upper hp.le).trans ?_
  exact (mul_le_mul_of_nonneg_left h' (by linarith [sizeConst_ge] : 0 ≤ sizeConst)).trans_eq
    (by ring)

theorem logRate_lower {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    2*(logRateConst c * x / (1+Real.log x)) ≤ x * Real.log 2 * width c x / 20 := by
  have hp := zero_lt_one.trans_le hx
  have hs : 0 < sizeConst := by linarith [sizeConst_ge]
  have hh : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hu := div_le_div_of_nonneg_left hc.le (zero_lt_one.trans_le (logSize_one hp.le))
    (logSize_refine hx)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  calc
    _ = x * Real.log 2 * (c / (2*sizeConst*(1+Real.log x))) / 20 := by
      unfold logRateConst
      field_simp
      ring
    _ ≤ _ := by unfold width; gcongr

theorem poly_log_absorb {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, Real.log (A*x^2) ≤ k*x/(1+Real.log x) := by
  have he := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).def
    (by positivity : 0 < k/6)
  filter_upwards [he, eventually_ge_atTop A, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hh hxl hl
  have hx := hA.trans_le hxl
  change ‖Real.log x ^ (2:ℝ)‖ ≤ k/6 * ‖x ^ (1:ℝ)‖ at hh
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx.le] at hh
  have h1 : Real.log (A*x^2) ≤ 3*Real.log x := by
    rw [Real.log_mul hA.ne' (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_le_log hA hxl]
  refine h1.trans ?_
  rw [le_div_iff₀ (by linarith : 0 < 1+Real.log x)]
  nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ Real.log x)]

theorem zone_absorb {c : ℝ} (hc : 0 < c) (W : Band c) :
    ∀ᶠ h : ℕ in atTop, zoneOuter W * (h:ℝ)^2 * zoneRate c h ≤
      Real.exp (-(logRateConst c * h / (1+Real.log h))) := by
  have ha := zoneOuter_pos W
  have he := tendsto_natCast_atTop_atTop.eventually (poly_log_absorb (logRateConst_pos hc) ha)
  filter_upwards [he, eventually_ge_atTop 1] with h hh hl
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hl
  have h0 := zero_lt_one.trans_le hp
  have hr := zoneRate_pos c h
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) hr.ne',
    zoneRate, Real.log_exp, Real.log_exp]
  linarith only [hh,logRate_lower hc hp]

theorem band_rows {c : ℝ} (hc : 0 < c) (W : Band c) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ) / (B h N : ℝ)| ≤ Real.exp (-(logRateConst c*h/(1+Real.log h))) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (zone_absorb hc W)
  obtain ⟨L,hL⟩ := exists_nat_ge W.L
  refine ⟨max (max 688 M) L,by omega,?_⟩
  intro h hh N hN
  exact (zone_rows hc W (hL.trans (Nat.cast_le.mpr (by omega : L ≤ h))) (by omega : 688 ≤ h)
    hN).trans (hM h (by omega))

theorem dyadic_log_rate :
    ∃ k : ℝ, 0 < k ∧ ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ) / (B h N : ℝ)| ≤ Real.exp (-(k*h/(1+Real.log h))) := by
  obtain ⟨c,hc,hc',hf⟩ := exists_log_zone
  exact ⟨logRateConst c,logRateConst_pos hc,band_rows hc ⟨0,le_rfl,fun T hT =>
    ⟨(width_le hT hc).trans_lt hc',hf T hT⟩⟩⟩

#check dyadic_log_rate
#print axioms zone_absorb
#print axioms dyadic_log_rate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def squarefreeWeight : ArithmeticFunction ℤ := liouville.pmul μ

theorem squarefreeWeight_eq (n : ℕ) : squarefreeWeight n = (μ n)^2 := by
  rw [squarefreeWeight, pmul_apply, sq]
  by_cases hs : Squarefree n
  · rw [liouville_apply hs.ne_zero, moebius_apply_of_squarefree hs]
  · rw [moebius_eq_zero_of_not_squarefree hs, mul_zero, mul_zero]

theorem sign_twist (f g : ArithmeticFunction ℤ) :
    liouville.pmul (f*g) = (liouville.pmul f)*(liouville.pmul g) := by
  ext n
  rw [pmul_apply, mul_apply, mul_apply, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [pmul_apply, pmul_apply, ← he, liouville_apply_mul]
  ring

theorem liouville_inverse : liouville * squarefreeWeight = 1 := by
  rw [squarefreeWeight, mul_comm]
  have h := sign_twist μ (ζ : ArithmeticFunction ℤ)
  rw [moebius_mul_coe_zeta, pmul_zeta] at h
  rw [← h]
  ext n
  rw [pmul_apply, one_apply]
  split
  · subst n
    rw [liouville_apply_one, mul_one]
  · rw [mul_zero]

def sieveCut (f : ArithmeticFunction ℤ) (K : ℕ) : ArithmeticFunction ℤ where
  toFun n := if n ≤ K then f n else 0
  map_zero' := by simp

theorem sieveCut_apply (f : ArithmeticFunction ℤ) (K n : ℕ) :
    sieveCut f K n = if n ≤ K then f n else 0 := rfl

theorem conv_zero_prefix {f : ArithmeticFunction ℤ} {K : ℕ}
    (hf : ∀ n ≤ K, f n = 0) (g : ArithmeticFunction ℤ) (n : ℕ) (hn : n ≤ K) :
    (f*g) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero (fun x hx => ?_)
  have he := Nat.mem_divisorsAntidiagonal.mp hx
  have hd : x.1 ∣ n := ⟨x.2, he.1.symm⟩
  rw [hf x.1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero he.2) hd).trans hn), zero_mul]

theorem conv_square_zero {f : ArithmeticFunction ℤ} {K : ℕ}
    (hf : ∀ n ≤ K, f n = 0) (n : ℕ) (hn : n < (K+1)^2) :
    (f*f) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero (fun x hx => ?_)
  by_cases h1 : x.1 ≤ K
  · rw [hf _ h1, zero_mul]
  by_cases h2 : x.2 ≤ K
  · rw [hf _ h2, mul_zero]
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [← he, sq] at hn
  exact False.elim (hn.not_ge (Nat.mul_le_mul (by omega) (by omega)))

def sieveCoeff (K : ℕ) : ArithmeticFunction ℤ :=
  sieveCut liouville K * sieveCut liouville K * squarefreeWeight

theorem sieve_algebra (K : ℕ) :
    (liouville - sieveCut liouville K) * (liouville - sieveCut liouville K) *
       squarefreeWeight = liouville - (sieveCut liouville K + sieveCut liouville K) +
       sieveCoeff K := by
  let a := sieveCut liouville K
  have he : (liouville - a) * (liouville - a) * squarefreeWeight =
      liouville * (liouville * squarefreeWeight) -
      (a * (liouville * squarefreeWeight) + a * (liouville * squarefreeWeight)) +
      a * a * squarefreeWeight := by ring
  rw [liouville_inverse, mul_one, mul_one] at he
  exact he

theorem sieve_split (K n : ℕ) (hn : n < (K+1)^2) :
    liouville n = 2 * sieveCut liouville K n - sieveCoeff K n := by
  let r := liouville - sieveCut liouville K
  have hr : ∀ m ≤ K, r m = 0 := by
    intro m hm
    simp [r, sub_eq_add_neg, sieveCut_apply, hm]
  have hz : (r*r*squarefreeWeight) n = 0 :=
    conv_zero_prefix (K := n) (fun m hm => conv_square_zero hr m (hm.trans_lt hn))
      squarefreeWeight n le_rfl
  unfold r at hz
  rw [sieve_algebra] at hz
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply] at hz
  linarith

#print axioms squarefreeWeight_eq
#print axioms liouville_inverse
#print axioms sieve_split
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction DyadicCheck

def sieveRow (h N : ℕ) (f : ArithmeticFunction ℤ) : ℝ :=
  ∑ i ∈ range N, (f (i+1) : ℝ) * baseRow (h-1) (N-(i+1))

def prefixPart (h N : ℕ) := sieveRow h N (sieveCut liouville (Nat.sqrt N))

def prefixEnergy (h N : ℕ) := sieveRow h N (sieveCoeff (Nat.sqrt N))

theorem row_liouville (h N : ℕ) (hh : 1 ≤ h) :
    (D h N : ℝ) = sieveRow h N liouville := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  cases N with
  | zero => simp [D,sieveRow]
  | succ n =>
    rw [D_cast, rows_kernel]
    simp only [sieveRow, Nat.succ_sub_one, Nat.add_sub_add_right, liouville_succ]

theorem row_quadratic (h N : ℕ) (hh : 1 ≤ h) :
    (D h N : ℝ) = 2 * prefixPart h N - prefixEnergy h N := by
  rw [row_liouville h N hh, prefixPart, prefixEnergy, sieveRow, sieveRow, sieveRow,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hn : i+1 ≤ N := mem_range.mp hi
  rw [sieve_split (Nat.sqrt N) (i+1) (hn.trans_lt (Nat.lt_succ_sqrt' N))]
  push_cast
  ring

theorem baseRow_mono_index (h : ℕ) : Monotone (baseRow h) := by
  cases h with
  | zero => exact fun _ _ _ => le_rfl
  | succ d =>
    apply monotone_nat_of_le_succ
    intro n
    rw [baseRec]
    exact le_add_of_nonneg_right (baseRow_pos _ _).le

theorem prefixPart_bound (h N : ℕ) :
    |prefixPart h N| ≤ (Nat.sqrt N : ℝ) * baseRow (h-1) (N-1) := by
  let K := Nat.sqrt N
  have hs : range K ⊆ range N := range_mono (Nat.sqrt_le_self N)
  let v (i : ℕ) := (sieveCut liouville K (i+1) : ℝ) * baseRow (h-1) (N-(i+1))
  change |∑ i ∈ range N, v i| ≤ _
  have he : ∑ i ∈ range K, v i = ∑ i ∈ range N, v i := by
    apply sum_subset hs
    intro i _ hn
    have hi : ¬i+1 ≤ K := hn ∘ mem_range.mpr
    simp only [v, sieveCut_apply, if_neg hi, Int.cast_zero, zero_mul]
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range K, baseRow (h-1) (N-1) := by
      apply sum_le_sum
      intro i hi
      have hi' : i+1 ≤ K := mem_range.mp hi
      rw [show v i = (liouville (i+1) : ℝ) * baseRow (h-1) (N-(i+1)) by
        simp only [v, sieveCut_apply, if_pos hi'], abs_mul, abs_of_pos (baseRow_pos _ _)]
      exact (mul_le_of_le_one_left (baseRow_pos _ _).le (liouville_abs _)).trans
        (baseRow_mono_index _ (by omega))
    _ = _ := by simp [K]

theorem sqrt_compare {h N : ℕ} (hN : 2^h ≤ N) :
    (Nat.sqrt N : ℝ) ≤ ((2:ℝ)^h)^(-(1/2:ℝ)) * N := by
  have hn : (2:ℝ)^h ≤ N := by exact_mod_cast hN
  have hp : 0 < (2:ℝ)^h := by positivity
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
    exact (Real.le_sqrt (by positivity) (by positivity)).2
      (by exact_mod_cast Nat.sqrt_le' N)
  have hl := Real.sqrt_le_sqrt hn
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, le_inv_mul_iff₀ (Real.sqrt_pos.2 hp)]
  exact (mul_le_mul hl hs (by positivity) (by positivity)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

theorem prefix_scaled {h N : ℕ} (hh : 1 ≤ h) (hN : 2^h ≤ N) :
    2*|prefixPart h N| ≤ (2*h:ℝ) * ((2:ℝ)^h)^(-(1/2:ℝ)) * (B h N : ℝ) := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have he := (prefixPart_bound (d+1) (n+1)).trans
    (mul_le_mul_of_nonneg_right (sqrt_compare hN) (baseRow_pos _ _).le)
  rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.cast_succ, mul_assoc] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (base_one_le n d) (by positivity))
  rw [B_cast]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms row_quadratic
#print axioms prefix_scaled
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

def qBound (m h : ℕ) := ((2:ℝ)^h)^(-alpha m)

def LowerEnergyAt (m h : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
    -prefixEnergy h (j*2^h) ≤ qBound m h * (B h (j*2^h) : ℝ)

def LowerEnergy : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, LowerEnergyAt m h

theorem WAt_real {m h : ℕ} (hm : 2 ≤ m) :
    WAt m h ↔ ∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
      (D h (j*2^h) : ℝ) ≤ qBound m h * (B h (j*2^h) : ℝ) := by
  unfold WAt qBound
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
  have hb : 0 ≤ (B h (j*2^h) : ℝ) := by unfold B; positivity
  rw [← exponent_bridge hm (by positivity) hb]
  norm_cast

theorem alpha_succ {m : ℕ} (hm : 2 ≤ m) : alpha m < alpha (m+1) := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [alpha, alpha, Nat.cast_succ, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem qBound_gap {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ h : ℕ in atTop,
      qBound (m+1) h + (2*h:ℝ) * ((2:ℝ)^h)^(-(1/2:ℝ)) ≤ qBound m h := by
  have ha := exp_absorb 0 2 (sub_pos.mpr (alpha_succ hm))
  have hb := exp_absorb 1 4 (sub_pos.mpr (alpha_range hm).2)
  filter_upwards [ha,hb] with h h1 h2
  rw [pow_zero, mul_one] at h1
  rw [pow_one] at h2
  have hp : 0 < (2:ℝ)^h := by positivity
  have h1' := mul_le_mul_of_nonneg_right h1
    (Real.rpow_pos_of_pos hp (-alpha (m+1))).le
  have h2' := mul_le_mul_of_nonneg_right h2
    (Real.rpow_pos_of_pos hp (-(1/2))).le
  rw [← Real.rpow_add hp, show alpha (m+1) - alpha m + -alpha (m+1) = -alpha m by ring] at h1'
  rw [← Real.rpow_add hp, show 1/2 - alpha m + -(1/2) = -alpha m by ring] at h2'
  unfold qBound
  linarith

theorem quadratic_transfer {m h N : ℕ} (hh : 1 ≤ h) (hN : 2^h ≤ N)
    (hg : qBound (m+1) h + (2*h:ℝ) * ((2:ℝ)^h)^(-(1/2:ℝ)) ≤ qBound m h) :
    ((D h N : ℝ) ≤ qBound (m+1) h * (B h N : ℝ) →
        -prefixEnergy h N ≤ qBound m h * (B h N : ℝ)) ∧
    (-prefixEnergy h N ≤ qBound (m+1) h * (B h N : ℝ) →
        (D h N : ℝ) ≤ qBound m h * (B h N : ℝ)) := by
  have he := row_quadratic h N hh
  have hb := prefix_scaled hh hN
  have hl := mul_le_mul_of_nonneg_right hg (by unfold B; positivity : 0 ≤ (B h N : ℝ))
  constructor
  · intro hD
    linarith only [he,hb,hl,hD,neg_le_abs (prefixPart h N)]
  · intro hQ
    linarith only [he,hb,hl,hQ,le_abs_self (prefixPart h N)]

theorem energy_of_W (hw : W) : LowerEnergy := by
  intro m hm
  obtain ⟨H,hH,h⟩ := hw (m+1) (by omega)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (qBound_gap hm)
  refine ⟨max H M, by omega, ?_⟩
  intro k hk j hj hj'
  have hN : 2^k ≤ j*2^k := by simpa using Nat.mul_le_mul_right (2^k) hj
  exact (quadratic_transfer (by omega : 1 ≤ k) hN (hM k (by omega))).1
    ((WAt_real (by omega : 2 ≤ m+1)).mp (h k (by omega)) j hj hj')

theorem W_of_energy (hw : LowerEnergy) : W := by
  intro m hm
  obtain ⟨H,hH,h⟩ := hw (m+1) (by omega)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (qBound_gap hm)
  refine ⟨max H M, by omega, ?_⟩
  intro k hk
  rw [WAt_real hm]
  intro j hj hj'
  have hN : 2^k ≤ j*2^k := by simpa using Nat.mul_le_mul_right (2^k) hj
  exact (quadratic_transfer (by omega : 1 ≤ k) hN (hM k (by omega))).2
    (h k (by omega) j hj hj')

theorem energy_iff_RH : LowerEnergy ↔ RiemannHypothesis :=
  (show LowerEnergy ↔ W from ⟨W_of_energy, energy_of_W⟩).trans W_iff_RH

#check row_quadratic
#check prefix_scaled
#check energy_iff_RH
#print axioms qBound_gap
#print axioms energy_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Real Finset

def BlockAt (m H N : ℕ) := ∀ h ≥ H, h ≤ N → WAt m h

def BudgetAt (m P N : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ N → ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧
    InputAt h e ∧ e ≤ (2:ℝ)^P * ((2:ℝ)^h)^(-alpha m)

theorem input_trivial (h : ℕ) : InputAt h 1 := by
  intro j _ _
  rw [one_mul]
  exact rows_order _ (fun _ => 1) (fun i => (le_abs_self _).trans (liouville_size i)) h _

theorem budget_trivial {h P m : ℕ} (hm : 2 ≤ m) (hh : h ≤ P) :
    1 ≤ (2:ℝ)^P * ((2:ℝ)^h)^(-alpha m) := by
  have hp : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hq : 0 < (2:ℝ)^h := by positivity
  rw [Real.rpow_neg hq.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
    (show alpha m ≤ 1 by linarith [(alpha_range hm).2])

theorem budget_of_block {m H N : ℕ} (hm : 2 ≤ m) (hw : BlockAt m H N) : BudgetAt m H N := by
  intro h hn
  by_cases hh : H ≤ h
  · have hp : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    exact ⟨((2:ℝ)^h)^(-alpha m),by positivity, Real.rpow_le_one_of_one_le_of_nonpos hp
      (neg_nonpos.mpr (alpha_range hm).1.le), (WAt_iff hm).mp (hw h hh hn),
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))⟩
  · exact ⟨1,zero_le_one,le_rfl,input_trivial h,budget_trivial hm (le_of_not_ge hh)⟩

theorem block_scale {m H N : ℕ} (hw : BudgetAt m H N)
    {r : ℝ} (hr : 3/4 ≤ r) (hr' : r < 1)
    (hsz : 1/2 ≤ (2:ℝ)^N * (1-r)) :
    ∃ h : ℕ, (2:ℝ)^h * (1-r) ≤ 1/2 ∧
      G r ≤ 56 + (4 * (2:ℝ)^H) * ((2:ℝ)^h) ^ nu m := by
  obtain ⟨h,_,_,hu,hs⟩ := liouville_slack r hr hr'
  have hq : 0 < (2:ℝ)^h := by positivity
  have hp := le_of_mul_le_mul_right (hu.trans hsz) (sub_pos.mpr hr')
  have hk := (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp hp
  obtain ⟨e,he,he',hi,hb⟩ := hw h hk
  refine ⟨h,hu,(hs e he he' hi).trans ?_⟩
  rw [nu, sub_eq_add_neg, Real.rpow_add hq, Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_right hb hq.le]

theorem block_F {m H N : ℕ} (hm : 2 ≤ m) (hw : BudgetAt m H N) :
    ∀ x : ℝ, ((2:ℝ)^N)⁻¹ < x → F x ≤ (60 * (2:ℝ)^H) * x ^ (-nu m) := by
  let C : ℝ := 60 * 2^H
  have hp2 : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  have hC : 60 ≤ C := by unfold C; linarith
  have hν := nu_range hm
  have hν0 : 0 < nu m := by linarith
  intro x hx'
  change F x ≤ C * x ^ (-nu m)
  have hx : 0 < x := lt_trans (by positivity) hx'
  by_cases h : x ≤ 1/4
  · have hr := Real.exp_pos (-x)
    have hr' := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
    have hl : 3/4 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have gap : x / 2 ≤ 1 - Real.exp (-x) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hr.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
      nlinarith [mul_le_mul_of_nonneg_right hl hx.le]
    have hsz : 1/2 ≤ (2:ℝ)^N * (1 - Real.exp (-x)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left gap (by positivity))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((inv_lt_iff_one_lt_mul₀' (by positivity)).mp hx').le (by norm_num)
    obtain ⟨k,hu,hg⟩ := block_scale hw hl hr' hsz
    have hk : (2:ℝ)^k ≤ x⁻¹ := by
      rw [← one_div, le_div_iff₀ hx]
      linarith [mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (2:ℝ)^k)]
    have hp := Real.rpow_le_rpow (by positivity) hk hν0.le
    rw [← Real.rpow_neg_eq_inv_rpow] at hp
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx (by linarith) (neg_nonpos.mpr hν0.le)
    rw [F]
    refine (mul_le_mul_of_nonneg_left hg hr.le).trans ?_
    refine (mul_le_of_le_one_left (by positivity) hr'.le).trans ?_
    have ht := one_le_mul_of_one_le_of_one_le hp2 h1
    unfold C
    linarith [mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 2^H by positivity)]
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

#print axioms budget_of_block
#print axioms block_F
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Set Finset

theorem block_mono {a C d : ℝ} (hd0 : 0 < d) (ha : 0 < a)
    (hu : ∀ x : ℝ, d < x → F x ≤ C * x ^ (a-1)) :
    MonotoneOn (fun x : ℝ => V x + C/a * x^a) (Ioi d) := by
  have hd (x : ℝ) (hx : d < x) :
      HasDerivAt (fun u : ℝ => V u + C/a * u^a) (-F x + C * x ^ (a-1)) x := by
    have h := (hasDerivAt_V (hd0.trans hx)).add
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl (hd0.trans hx).ne')).const_mul (C/a))
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at h
    exact h
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -F x + C * x ^ (a-1))
    (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  linarith [hu x (interior_subset hx)]

theorem block_rise {a A d : ℝ} (ha : a ≤ 1) (hA : 0 ≤ A)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi d))
    {x t : ℝ} (hx1 : 1 ≤ x) (ht : 0 < t) (htd : d < t) :
    V (x*t) - V ((x+1)*t) ≤ A * (x^a/x) * t^a := by
  have hx : 0 < x := by linarith
  have ht' := htd.trans_le (le_mul_of_one_le_left ht.le hx1)
  have he := hm (show x*t ∈ Set.Ioi d from ht')
    (show (x+1)*t ∈ Set.Ioi d from ht'.trans (by linarith))
    (show x*t ≤ (x+1)*t by linarith)
  simp only [Real.mul_rpow hx.le ht.le, Real.mul_rpow (by positivity : 0 ≤ x+1) ht.le] at he
  have h := mul_le_mul_of_nonneg_left (pow_rise ha hx) (mul_nonneg hA (Real.rpow_nonneg ht.le a))
  linarith

theorem block_gap {a A R t d : ℝ} (ha : a ≤ 1/2) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi d))
    (ht : 0 < t) (htd : d < t) (n : ℕ) (hn : 1 ≤ n) (hV : V (n*t) ≤ R * (n*t)^a) :
    gap t n ≤ (R+A)*t^a * major n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd := block_rise (show a ≤ 1 by linarith) hA hm hn' ht htd
  have hn0 : 0 < (n:ℝ) := by linarith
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

theorem block_upper {a A R d c : ℝ} (hc : 0 < c) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hstep : d+(R+A)*(27/28) ≤ R)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi c))
    (hK : ∀ t : ℝ, 0 < t → |K t| ≤ d*t^a) (t : ℝ) (htc : c < t) :
    V t ≤ R*t^a := by
  have ht := hc.trans htc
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
      apply block_gap ha' hA hR0 hm ht htc _ (by omega)
      have hb : (2:ℝ) ≤ ((2*i+2:ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2*i+2)
      apply ih _ (htc.trans_le (le_mul_of_one_le_left ht.le (by linarith))) (by positivity)
      rw [pow_succ, mul_assoc] at hk
      exact hk.trans_le <| mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb ht.le) (by positivity)
    have he := major_HasSum (by positivity : 0 ≤ (R+A)*t^a) (gap_sums ht).2 hn
    have hk' := (abs_le.mp (hK t ht)).2
    have hr := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos ht a).le
    linarith

theorem block_lower {a A R d c : ℝ} (hc : 0 < c) (ha' : a ≤ 1/2)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hstep : d+(R+A)*(27/28) ≤ R)
    (hm : MonotoneOn (fun x : ℝ => V x + A*x^a) (Set.Ioi c))
    (hK : ∀ t : ℝ, 0 < t → |K t| ≤ d*t^a)
    (hu : ∀ t : ℝ, c < t → V t ≤ R*t^a) (t : ℝ) (htc : c < t) :
    -((2*R+A)*t^a) ≤ V t := by
  have ht := hc.trans htc
  have hfirst : gap t 1 ≤ (V t+A*t^a)/2 := by
    have hh := block_rise (by linarith : a ≤ 1) hA hm (show (1:ℝ)≤1 from le_rfl) ht htc
    norm_num [gap, U] at hh ⊢
    linarith
  have hsum : HasSum (fun j : ℕ => gap t (2*(j+1)+1)) (K t-gap t 1) := by
    simpa only [sum_range_one, mul_zero, zero_add] using
      (hasSum_nat_add_iff' (f := fun i => gap t (2*i+1)) 1).mpr (gap_sums ht).1
  have hn (i : ℕ) : gap t (2*(i+1)+1) ≤ (R+A)*t^a * major ((2*i+2:ℕ) : ℝ) := by
    have hi : 1 ≤ 2*(i+1)+1 := by omega
    refine (block_gap ha' hA hR hm ht htc _ hi (hu _ (htc.trans_le
      (le_mul_of_one_le_left ht.le (by exact_mod_cast hi))))).trans ?_
    have hn' : ((2*i+2:ℕ):ℝ) ≤ ((2*(i+1)+1:ℕ):ℝ) := by
      exact_mod_cast (by omega : 2*i+2 ≤ 2*(i+1)+1)
    exact mul_le_mul_of_nonneg_left (major_mono (by positivity) hn') (by positivity)
  have he := major_HasSum (by positivity : 0 ≤ (R+A)*t^a) hsum hn
  have hk' := (abs_le.mp (hK t ht)).1
  have hr := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos ht a).le
  linarith

#print axioms block_upper
#print axioms block_lower
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Set

def cutoff (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

theorem cutoff_le_one (n : ℕ) : cutoff n ≤ 1 := by
  unfold cutoff
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem block_V {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ H N : ℕ, BudgetAt m H N →
      ∀ x : ℝ, cutoff N < x → |V x| ≤ C*2^H*x^alpha m := by
  obtain ⟨ha,ha'⟩ := alpha_range hm
  obtain ⟨d,hd,hK⟩ := K_bound ha ha'
  refine ⟨2*(1+28*d)+55*(64/alpha m),by positivity,?_⟩
  intro H N hw
  let A : ℝ := (60*2^H)/alpha m
  let R := 1+28*d+27*A
  have hA : 0 ≤ A := by unfold A; positivity
  have hR : 1 ≤ R := by unfold R; linarith
  have hR0 : 0 ≤ R := by linarith
  have hstep : d+(R+A)*(27/28) ≤ R := by unfold R; linarith
  have hmono : MonotoneOn (fun x : ℝ => V x + A*x^alpha m) (Ioi (cutoff N)) := by
    apply block_mono (cutoff_pos N) ha
    rw [show alpha m - 1 = -nu m by unfold nu; ring]
    exact block_F hm hw
  have h1 := block_upper (cutoff_pos N) ha ha'.le hA hR hstep hmono hK
  have h2 := block_lower (cutoff_pos N) ha'.le hA hR0 hstep hmono hK h1
  intro t ht
  have ht0 := (cutoff_pos N).trans ht
  have hbound : |V t| ≤ (2*R+A)*t^alpha m := abs_le.mpr ⟨h2 t ht,
    (h1 t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  have hp : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  have hA' : A ≤ (64/alpha m)*2^H := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold R
  linarith [le_mul_of_one_le_right (show 0 ≤ 1+28*d by positivity) hp]

theorem heat_quarter {x : ℝ} (hx : 0 < x) : exp (-x) * x^(1/4:ℝ) ≤ 1 := by
  have h : x^(1/4:ℝ) ≤ exp x := by
    refine le_trans ?_ (Real.add_one_le_exp x)
    rcases le_total x 1 with h|h
    · linarith [Real.rpow_le_one hx.le h (show (0:ℝ) ≤ 1/4 by norm_num)]
    · have hh := Real.rpow_le_rpow_of_exponent_le h (show (1/4:ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at hh
      linarith
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le

theorem V_quarter :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → |V t| ≤ A*t^(-(1/4:ℝ)) := by
  let f (n : ℕ) := 1/(n:ℝ)^(1/4+1:ℝ)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨∑' n, f n,tsum_nonneg (fun n => by unfold f; positivity),?_⟩
  intro t ht
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hv := (V_sum ht).norm
  unfold V
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hv)
    (by positivity : 0 ≤ t^(1/4:ℝ))).trans ?_
  rw [← tsum_mul_right]
  refine (hv.mul_right _).tsum_le_tsum (fun n => ?_) hf
  rcases eq_or_ne n 0 with rfl|hn
  · simp only [vterm, Nat.cast_zero, div_zero, zero_mul, norm_zero]
    unfold f
    positivity
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hh := heat_quarter (mul_pos hn0 ht)
  rw [Real.mul_rpow hn0.le ht.le] at hh
  have hp := mul_le_of_le_one_left (by positivity : 0 ≤ exp (-((n:ℝ)*t)) *
    ((n:ℝ)^(1/4:ℝ) * t^(1/4:ℝ))) (liouville_abs n)
  dsimp only [f]
  rw [vterm, heat, neg_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn0,
    abs_of_pos (Real.exp_pos _), Real.rpow_add_one hn0.ne', le_div_iff₀ (by positivity)]
  field_simp
  exact (le_of_eq (by ring)).trans (hp.trans hh)

#print axioms block_V
#print axioms V_quarter
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set MeasureTheory Filter Asymptotics
open scoped Topology

def cutV (N : ℕ) := (Ioi (cutoff N)).indicator (fun t : ℝ => (V t : ℂ))
def cutJ (N : ℕ) (z : ℂ) := mellin (cutV N) (z-1)
def vIntegrand (z : ℂ) (t : ℝ) := (t:ℂ)^(z-1-1) * (V t : ℂ)

theorem cutJ_diff (N : ℕ) {z : ℂ} (hz : z.re < 2) :
    DifferentiableAt ℂ (cutJ N) z := by
  have hfc : LocallyIntegrableOn (fun t : ℝ => (V t : ℂ)) (Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    intro x hx
    exact (Complex.continuous_ofReal.continuousAt.comp
      (hasDerivAt_V hx).continuousAt).continuousWithinAt
  have hf : LocallyIntegrableOn (cutV N) (Ioi 0) := by
    intro x hx
    obtain ⟨S,hS,h⟩ := hfc x hx
    exact ⟨S,hS,h.indicator measurableSet_Ioi⟩
  have hd : DifferentiableAt ℂ (mellin (cutV N)) (z-1) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := (z-1).re-1) hf ?_ ?_ ?_ ?_
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (cutoff N)] with t ht
      have ht' := (cutoff_pos N).trans ht
      rw [cutV, indicator_of_mem (show t ∈ Ioi (cutoff N) from ht), norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr ht'),
        one_mul]
      simpa only [one_div] using V_envelope ht'
    · rw [sub_re, one_re]; linarith
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (cutoff_pos N))] with t ht
      have hn : t ∉ Ioi (cutoff N) := not_lt.mpr (le_of_lt ht)
      simp [cutV,indicator_of_notMem hn]
    · linarith
  exact hd.comp z (differentiableAt_id.sub_const 1)

theorem cutJ_eq (N : ℕ) (z : ℂ) :
    cutJ N z = ∫ t in Ioi (cutoff N), vIntegrand z t := by
  unfold cutJ mellin
  have he : (fun t : ℝ => (t:ℂ)^(z-1-1) • cutV N t) =
      (Ioi (cutoff N)).indicator (vIntegrand z) := by
    funext t
    by_cases ht : t ∈ Ioi (cutoff N)
    · simp only [cutV,indicator_of_mem ht,smul_eq_mul,vIntegrand]
    · simp only [cutV,indicator_of_notMem ht,smul_zero]
  rw [he,setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (cutoff_pos N).le)]

theorem vIntegrand_norm (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖vIntegrand z t‖ = t^(z.re-2) * |V t| := by
  rw [vIntegrand,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,norm_real,Real.norm_eq_abs,
    sub_re,sub_re,one_re,sub_sub,show (1:ℝ)+1 = 2 by norm_num]

theorem vIntegrand_cont (z : ℂ) : ContinuousOn (vIntegrand z) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hp : (t:ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    exact Or.inl ht'
  exact ((continuous_ofReal.continuousAt.cpow continuousAt_const hp).mul
    (continuous_ofReal.continuousAt.comp (hasDerivAt_V ht').continuousAt)).continuousWithinAt

def blockMass (a : ℝ) : ℝ :=
  (∫ t in Ioc (0:ℝ) 1, t^a) + ∫ t in Ioi (1:ℝ), t^(-(3/2:ℝ))

theorem block_pair_bound {f : ℝ → ℂ} {a C : ℝ} (ha : -1 < a)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h0 : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t‖ ≤ C*t^a)
    (h1 : ∀ t : ℝ, 1 < t → ‖f t‖ ≤ C*t^(-(3/2:ℝ))) :
    IntegrableOn f (Ioi 0) ∧ ‖∫ t in Ioi 0, f t‖ ≤ C*blockMass a := by
  have hi : IntegrableOn (fun t : ℝ => t^a) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha).1
  have hk := integrableOn_Ioi_rpow_of_lt (show -(3/2:ℝ) < -1 by norm_num) zero_lt_one
  have hs : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  have ht : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hfi : IntegrableOn f (Ioc 0 1) := by
    refine (hi.const_mul C).mono' (hf.mono_set hs) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht'
    exact h0 t ht'.1 ht'.2
  have hfk : IntegrableOn f (Ioi 1) := by
    refine (hk.const_mul C).mono' (hf.mono_set ht) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht'
    exact h1 t ht'
  have hu := hfi.union hfk
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hu
  refine ⟨hu,?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union hdis measurableSet_Ioi hfi.norm hfk.norm,blockMass,mul_add,
    ← integral_const_mul,← integral_const_mul]
  refine add_le_add (integral_mono_ae hfi.norm (hi.const_mul C) ?_)
    (integral_mono_ae hfk.norm (hk.const_mul C) ?_)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht'
    exact h0 t ht'.1 ht'.2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht'
    exact h1 t ht'

#print axioms cutJ_diff
#print axioms block_pair_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set MeasureTheory Filter

theorem vIntegrand_tail {z : ℂ} (hz : z.re ≤ 3/2) {t : ℝ} (ht : 1 < t) :
    ‖vIntegrand z t‖ ≤ t^(-(3/2:ℝ)) := by
  have hp := zero_lt_one.trans ht
  rw [vIntegrand_norm z hp]
  refine (mul_le_mul_of_nonneg_left (V_envelope hp) (by positivity :
    0 ≤ t^(z.re-2))).trans ?_
  rw [one_div,← Real.rpow_neg_one t,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)

theorem cutJ_bound {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : nu m < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ H N : ℕ, BudgetAt m H N →
      ∀ z : ℂ, b ≤ z.re → z.re ≤ 3/2 → ‖cutJ N z‖ ≤ C * 2^H := by
  obtain ⟨C,hC,hV⟩ := block_V hm
  let a := b-2+alpha m
  have ha : -1 < a := by unfold a; unfold nu at hb; linarith
  refine ⟨(C+1)*(|blockMass a|+1),by positivity,?_⟩
  intro H N hw z hz hz'
  let f := (Ioi (cutoff N)).indicator (vIntegrand z)
  have hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    ((vIntegrand_cont z).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have he : cutJ N z = ∫ t in Ioi 0, f t := by
    unfold f
    rw [cutJ_eq,setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi (cutoff_pos N).le)]
  have h1 : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ (C+1)*2^H :=
    one_le_mul_of_one_le_of_one_le (by linarith) h1
  rw [he]
  have hsmall : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t‖ ≤ (C+1)*2^H*t^a := by
    intro t ht ht'
    by_cases h : t ∈ Ioi (cutoff N)
    · rw [show f t = vIntegrand z t from indicator_of_mem h _,vIntegrand_norm z ht]
      refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht ht'
        (show b-2 ≤ z.re-2 by linarith)) (hV H N hw t h) (abs_nonneg _) (by positivity)).trans ?_
      rw [show a = b-2+alpha m from rfl,Real.rpow_add ht]
      have hu := mul_le_mul_of_nonneg_right (show C*2^H ≤ (C+1)*2^H by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (show 0 ≤ t^(b-2)*t^alpha m by positivity)
      exact (le_of_eq (by ring)).trans hu
    · rw [show f t = 0 from indicator_of_notMem h _,norm_zero]
      positivity
  have hbig : ∀ t : ℝ, 1 < t → ‖f t‖ ≤ (C+1)*2^H*t^(-(3/2:ℝ)) := by
    intro t ht
    have h : t ∈ Ioi (cutoff N) := (cutoff_le_one N).trans_lt ht
    rw [show f t = vIntegrand z t from indicator_of_mem h _]
    exact (vIntegrand_tail hz' ht).trans (le_mul_of_one_le_left (by positivity) h2)
  refine le_trans (block_pair_bound ha hf hsmall hbig).2 ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self (blockMass a)]) (by positivity)) (by positivity)

theorem vIntegrand_quarter {z : ℂ} (hz : z.re = 3/2)
    {A : ℝ} (hA : ∀ t : ℝ, 0 < t → |V t| ≤ A*t^(-(1/4:ℝ))) {t : ℝ} (ht : 0 < t) :
    ‖vIntegrand z t‖ ≤ A*t^(-(3/4:ℝ)) := by
  rw [vIntegrand_norm z ht,hz]
  refine (mul_le_mul_of_nonneg_left (hA t ht) (by positivity :
    0 ≤ t^((3:ℝ)/2-2))).trans ?_
  rw [mul_left_comm, ← Real.rpow_add ht, show (3:ℝ)/2-2+-(1/4) = -(3/4) by norm_num]

theorem cutJ_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ z : ℂ, z.re = 3/2 →
      ‖J z-cutJ N z‖ ≤ C * (cutoff N)^(1/4:ℝ) := by
  obtain ⟨A,hA,ha⟩ := V_quarter
  refine ⟨(A+1)*4,by positivity,?_⟩
  intro N z hz
  have hg {x : ℝ} (hx : 0 < x) := vIntegrand_quarter hz (A := A+1) (fun t ht =>
    (ha t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hx
  have hi : IntegrableOn (vIntegrand z) (Ioi 0) :=
    (block_pair_bound (C := A+1) (a := -(3/4:ℝ)) (by norm_num)
      ((vIntegrand_cont z).aestronglyMeasurable measurableSet_Ioi)
      (fun _ h _ => hg h) (fun _ h => (vIntegrand_tail hz.le h).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))).1
  have he : J z = ∫ t in Ioi 0, vIntegrand z t := by
    simp only [J,mellin,vIntegrand,smul_eq_mul]
  have hp := cutoff_pos N
  rw [he,cutJ_eq, ← setIntegral_sdiff measurableSet_Ioi hi (Ioi_subset_Ioi hp.le),
    Ioi_sdiff_Ioi]
  have hr : IntegrableOn (fun t : ℝ => t^(-(3/4:ℝ))) (Ioc 0 (cutoff N)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := cutoff N) (by norm_num)).1
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc 0 (cutoff N)),
      ‖vIntegrand z t‖ ≤ (A+1)*t^(-(3/4:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hg ht.1
  refine (norm_integral_le_of_norm_le (hr.const_mul (A+1)) hbound).trans ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hp.le,
      integral_rpow (Or.inl (by norm_num)),show -(3/4:ℝ)+1 = 1/4 by norm_num,
      Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)]
  exact le_of_eq (by ring)

#print axioms cutJ_bound
#print axioms cutJ_error
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set

def blockBox (s : ℂ) (b : ℝ) :=
  Icc b (3/2:ℝ) ×ℂ Icc (s.im-4) (s.im+4)

theorem compact_blockBox (s : ℂ) (b : ℝ) : IsCompact (blockBox s b) :=
  isCompact_Icc.reProdIm isCompact_Icc

def tilt (s : ℂ) (u : ℝ) (z : ℂ) :=
  Complex.exp ((u:ℂ)*((z-s)^2+4*(z-s))/32)

theorem tilt_norm (s : ℂ) (u : ℝ) (z : ℂ) :
    ‖tilt s u z‖ = Real.exp (u*((z.re-s.re)^2-(z.im-s.im)^2+4*(z.re-s.re))/32) := by
  rw [tilt, Complex.norm_exp]
  congr 1
  rw [div_ofNat_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re,
    sq, mul_re, mul_re, sub_re, sub_im, re_ofNat, im_ofNat]
  ring

theorem block_edge {s z : ℂ} {b : ℝ} (hb : 1/2 < b) (hs : b < s.re)
    (hs' : s.re < 1) (hz : z ∈ frontier (blockBox s b)) (hne : z.re ≠ 3/2) :
    (z.re-s.re)^2-(z.im-s.im)^2+4*(z.re-s.re) ≤ -2*(s.re-b) := by
  have hz' := (compact_blockBox s b).isClosed.frontier_subset hz
  have h1 : b ≤ z.re := hz'.1.1
  have h2 : z.re ≤ 3/2 := hz'.1.2
  have h3 : -1 ≤ z.re-s.re := by linarith
  have h4 : z.re-s.re ≤ 1 := by linarith
  rw [blockBox,frontier_reProdIm,closure_Icc,closure_Icc,frontier_Icc (by linarith : b ≤ 3/2),
    frontier_Icc (by linarith : s.im-4 ≤ s.im+4)] at hz
  rcases hz with h|h
  · have hi : z.im = s.im-4 ∨ z.im = s.im+4 := h.2
    have hx := mul_nonneg (by linarith : 0 ≤ 1+(z.re-s.re)) (by linarith : 0 ≤ 1-(z.re-s.re))
    rcases hi with hi|hi <;> rw [hi] <;> nlinarith
  · have hr : z.re = b ∨ z.re = 3/2 := h.1
    have hzb := hr.resolve_right hne
    have hx := mul_nonpos_of_nonpos_of_nonneg (by linarith : z.re-s.re ≤ 0)
      (by linarith : 0 ≤ 1+(z.re-s.re))
    nlinarith [sq_nonneg (z.im-s.im)]

theorem block_maximum {f : ℂ → ℂ} {s : ℂ} {b u A : ℝ} (hb : 1/2 < b) (hs : b < s.re)
    (hs' : s.re < 1) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hd : ∀ z ∈ blockBox s b, DifferentiableAt ℂ f z)
    (hglobal : ∀ z ∈ blockBox s b, ‖f z‖ ≤ A)
    (hright : ∀ z ∈ blockBox s b, z.re = 3/2 → ‖f z‖ ≤ A * Real.exp (-u/4)) :
    ‖f s‖ ≤ A * Real.exp (-(u*(s.re-b)/16)) := by
  let g (z : ℂ) := f z * tilt s u z
  have hbox := compact_blockBox s b
  have hc : DiffContOnCl ℂ g (blockBox s b) := by
    apply DifferentiableOn.diffContOnCl
    rw [hbox.isClosed.closure_eq]
    intro z hz
    exact ((hd z hz).mul (show DifferentiableAt ℂ (tilt s u) z by
      unfold tilt; fun_prop)).differentiableWithinAt
  have hm : s ∈ closure (blockBox s b) :=
    subset_closure (show s ∈ blockBox s b from ⟨⟨hs.le,by linarith⟩,⟨by linarith,by linarith⟩⟩)
  have he : g s = f s := by simp [g,tilt]
  rw [← he]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbox.isBounded hc ?_ hm
  intro z hz
  have hi := hbox.isClosed.frontier_subset hz
  rw [show g z = f z * tilt s u z from rfl,norm_mul,tilt_norm]
  by_cases hr : z.re = 3/2
  · refine (mul_le_mul_of_nonneg_right (hright z hi hr) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    have h1 : -1 ≤ z.re-s.re := by linarith
    have h2 : z.re-s.re ≤ 1 := by linarith
    have hx := mul_nonneg (by linarith : 0 ≤ 1+(z.re-s.re)) (by linarith : 0 ≤ 1-(z.re-s.re))
    have h3 : (z.re-s.re)^2-(z.im-s.im)^2+4*(z.re-s.re)-8 ≤ -2*(s.re-b) := by
      nlinarith [sq_nonneg (z.im-s.im)]
    linarith [mul_le_mul_of_nonneg_left h3 hu]
  · refine (mul_le_mul_of_nonneg_right (hglobal z hi) (Real.exp_pos _).le).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (block_edge hb hs hs' hz hr) hu]

#print axioms block_maximum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set

def blockSignal (z : ℂ) := Gamma z * riemannZeta (2*z)
def blockError (N : ℕ) (z : ℂ) := blockSignal z - regularZeta z * cutJ N z
def blockTime (N : ℕ) : ℝ := N * Real.log 2

theorem blockTime_nonneg (N : ℕ) : 0 ≤ blockTime N :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le

theorem cutoff_eq_exp (N : ℕ) : (cutoff N)^(1/4:ℝ) = Real.exp (-blockTime N / 4) := by
  rw [Real.rpow_def_of_pos (cutoff_pos N),cutoff,Real.log_inv,Real.log_pow,blockTime]
  congr 1
  ring

theorem blockSignal_diff {z : ℂ} (hz : 1/2 < z.re) :
    DifferentiableAt ℂ blockSignal z := by
  have hΓ : ∀ n : ℕ, z ≠ -n := by
    intro n heq
    rw [heq, neg_re, natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 2*z ≠ 1 := by
    intro eq
    have h := congrArg Complex.re eq
    rw [two_mul, add_re, one_re] at h
    linarith
  exact (differentiableAt_Gamma z hΓ).mul ((differentiableAt_riemannZeta h1).comp z
    (differentiableAt_id.const_mul 2))

theorem blockError_diff (N : ℕ) {z : ℂ} (hz : 1/2 < z.re) (hz' : z.re ≤ 3/2) :
    DifferentiableAt ℂ (blockError N) z :=
  (blockSignal_diff hz).sub ((regularZeta_diff (ne_zero_of_re_pos (by linarith))).mul
    (cutJ_diff N (by linarith)))

theorem blockError_right (N : ℕ) {z : ℂ} (hz : z.re = 3/2) :
    blockError N z = regularZeta z * (J z - cutJ N z) := by
  have h1 : 1 < z.re := by linarith
  have hn : z ≠ 1 := by rintro rfl; norm_num at hz
  rw [blockError,blockSignal, ← J_product z h1, regularZeta_eq
    (ne_zero_of_re_pos (by linarith)) hn, mul_sub]

theorem block_detector {m : ℕ} (hm : 2 ≤ m) {s : ℂ} {b : ℝ}
    (hb : nu m < b) (hs : b < s.re) (hs' : s.re < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ H N : ℕ, BudgetAt m H N →
      ‖blockError N s‖ ≤ C*2^H*Real.exp (-(blockTime N*(s.re-b)/16)) := by
  obtain ⟨D,hD,hcut⟩ := cutJ_bound hm hb
  obtain ⟨E,hE,herr⟩ := cutJ_error
  have hb' : 1/2 < b := (nu_range hm).1.trans hb
  have hr : ContinuousOn regularZeta (blockBox s b) := fun z hz =>
    (regularZeta_diff (ne_zero_of_re_pos (by
      have h : b ≤ z.re := hz.1.1
      linarith))).continuousAt.continuousWithinAt
  have hg : ContinuousOn blockSignal (blockBox s b) := fun z hz =>
    (blockSignal_diff (hb'.trans_le hz.1.1)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := (compact_blockBox s b).exists_bound_of_continuousOn hr
  obtain ⟨B,hB⟩ := (compact_blockBox s b).exists_bound_of_continuousOn hg
  let C := |B| + |A| * D + |A| * E + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro H N hw
  have hH : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  have hd : ∀ z ∈ blockBox s b, DifferentiableAt ℂ (blockError N) z :=
    fun z hz => blockError_diff N (hb'.trans_le hz.1.1) hz.1.2
  refine block_maximum hb' hs hs' (blockTime_nonneg N) (by positivity) hd ?_ ?_
  · intro z hz
    have ha := (hA z hz).trans (le_abs_self A)
    have hg' := (hB z hz).trans (le_abs_self B)
    have hj := hcut H N hw z hz.1.1 hz.1.2
    rw [blockError]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hg'.trans (le_mul_of_one_le_right (abs_nonneg B) hH))
      (mul_le_mul ha hj (norm_nonneg _) (abs_nonneg A))).trans ?_
    rw [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    linarith [mul_nonneg (abs_nonneg A) hE.le]
  · intro z hz hr'
    rw [blockError_right N hr', norm_mul, ← cutoff_eq_exp]
    have ha := (hA z hz).trans (le_abs_self A)
    refine (mul_le_mul ha (herr N z hr') (norm_nonneg _) (abs_nonneg A)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_mul_of_one_le_right hC.le hH))
      (Real.rpow_nonneg (cutoff_pos N).le _)
    unfold C
    linarith [abs_nonneg B, mul_nonneg (abs_nonneg A) hD.le]

#print axioms block_detector
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter

def GoodBlocks : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧ BlockAt m H (128*m*H)

theorem block_gain {m H : ℕ} {s b : ℝ} (hg : 1 ≤ 4*(m:ℝ)*(s-b)) :
    (2:ℝ)^H * Real.exp (-(blockTime (128*m*H)*(s-b)/16)) ≤ ((2:ℝ)^H)⁻¹ := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 2*(H:ℝ)*Real.log 2)
  rw [show (2:ℝ)^H = Real.exp ((H:ℝ)*Real.log 2) by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  unfold blockTime
  push_cast
  linarith

theorem budget_failure {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hz : riemannZeta s = 0) (hs : nu m + 1/(2*(m:ℝ)) ≤ s.re) :
    ∃ M : ℕ, ∀ H ≥ M, ¬ BudgetAt m H (128*m*H) := by
  let b := (nu m+s.re)/2
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hgap : nu m < s.re := by linarith [show 0 < 1/(2*(m:ℝ)) by positivity]
  have hb : nu m < b := by unfold b; linarith
  have hb' : b < s.re := by unfold b; linarith
  have hhalf := (nu_range hm).1.trans hgap
  have hpos : 0 < s.re := by linarith
  have hs' : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  obtain ⟨C,hC,hbound⟩ := block_detector hm hb hb' hs'
  have hsig : 0 < ‖blockSignal s‖ := norm_pos_iff.mpr
    (mul_ne_zero (Gamma_ne_zero_of_re_pos hpos)
      (riemannZeta_ne_zero_of_one_le_re (by rw [two_mul,add_re]; linarith)))
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (C/‖blockSignal s‖) (show (1:ℝ) < 2 by norm_num)
  refine ⟨M,?_⟩
  intro H hH hw
  have h1 := hbound H _ hw
  have hn : s ≠ 1 := by rintro rfl; norm_num at hs'
  rw [blockError,regularZeta_eq (ne_zero_of_re_pos hpos) hn,hz,mul_zero,zero_mul,sub_zero,
      mul_assoc] at h1
  have hg : 1 ≤ 4*(m:ℝ)*(s.re-b) := by
    have h2 := (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mp (le_sub_iff_add_le'.mpr hs)
    unfold b
    linarith
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (block_gain hg) hC.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h2
  have h3 := (div_lt_iff₀ hsig).mp (hM.trans_le
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hH))
  linarith

theorem block_failure {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hz : riemannZeta s = 0) (hs : nu m + 1/(2*(m:ℝ)) ≤ s.re) :
    ∃ M : ℕ, ∀ H ≥ M, ∃ h : ℕ, H ≤ h ∧ h ≤ 128*m*H ∧ ¬WAt m h := by
  obtain ⟨M,hM⟩ := budget_failure hm hz hs
  refine ⟨M,?_⟩
  intro H hH
  by_contra! h
  exact hM H hH (budget_of_block hm (fun k hk hl => h k hk hl))

theorem RH_of_blocks (hw : GoodBlocks) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs hz
  have hp : 0 < s.re-1/2 := sub_pos.mpr hs
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/(s.re-1/2)))
  have hm1 : (1:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm2 : 2 ≤ m := by
    have : 1 < m := by exact_mod_cast hm1
    omega
  have he := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hm)
  have hs' : nu m + 1/(2*(m:ℝ)) ≤ s.re := by
    have hmp : 0 < (m:ℝ) := by linarith
    have hv : nu m + 1/(2*(m:ℝ)) = 1/2 + 1/m := by
      unfold nu alpha
      field_simp
      ring
    rw [hv]
    exact le_sub_iff_add_le'.mp ((div_le_iff₀ hmp).mpr (by linarith))
  obtain ⟨M,hM⟩ := block_failure hm2 hz hs'
  obtain ⟨H,hH,he'⟩ := hw m hm2 M
  obtain ⟨k,hk,hk',hbad⟩ := hM H hH
  exact hbad (he' k hk hk')

theorem blocks_iff_RH : GoodBlocks ↔ RiemannHypothesis := by
  refine ⟨RH_of_blocks,?_⟩
  intro hr m hm M
  obtain ⟨H,_,hH⟩ := W_of_RH hr m hm
  exact ⟨max M H,le_max_left _ _,fun k hk _ => hH k ((le_max_right _ _).trans hk)⟩

#check block_failure
#check blocks_iff_RH
#print axioms budget_failure
#print axioms block_failure
#print axioms RH_of_blocks
#print axioms blocks_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Filter DyadicCheck

def ConstantBlocks : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧ BlockAt m H (1024*H)

def Prior (n : ℕ) : Prop :=
  ∀ᶠ h : ℕ in atTop, InputAt h (((2:ℝ)^h)^(-alpha n))

theorem prior_one : Prior 1 := by
  refine Eventually.of_forall fun h => ?_
  simpa only [show alpha 1 = 0 by norm_num [alpha],neg_zero,Real.rpow_zero] using
    input_trivial h

theorem alpha_complement {n : ℕ} (hn : 1 ≤ n) :
    alpha n + 1/(2*(n:ℝ)) = 1/2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold alpha
  field_simp
  ring

theorem budget_exponent {h n P : ℕ} (hn : 1 ≤ n) (hh : h ≤ 2*n*P) :
    ((2:ℝ)^h)^(-alpha n) ≤ (2:ℝ)^P * ((2:ℝ)^h)^(-alpha (8*n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : alpha (8*n)-alpha n ≤ 1/(2*(n:ℝ)) := by
    linarith [alpha_complement hn,(alpha_range (show 2 ≤ 8*n by omega)).2]
  have h' : (h:ℝ) ≤ 2*(n:ℝ)*P := by exact_mod_cast hh
  have ht : (h:ℝ)*(alpha (8*n)-alpha n) ≤ (P:ℝ) := by
    refine (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg h)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast (2:ℝ) P,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem budget_from_prior {H P n h₀ : ℕ} (hn : 1 ≤ n)
    (hp : h₀ ≤ P) (hl : n*P ≤ H) (hu : H ≤ 2*n*P)
    (ha : ∀ h ≥ h₀, InputAt h (((2:ℝ)^h)^(-alpha n)))
    (hw : BlockAt (8*n) H (1024*H)) :
    BudgetAt (8*n) P (128*(8*n)*P) := by
  have hn8 : 2 ≤ 8*n := by omega
  intro h hh
  by_cases hH : H ≤ h
  · have hN : h ≤ 1024*H := by linarith
    have hx : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    exact ⟨((2:ℝ)^h)^(-alpha (8*n)), by positivity, Real.rpow_le_one_of_one_le_of_nonpos hx
      (neg_nonpos.mpr (alpha_range hn8).1.le), (WAt_iff hn8).mp (hw h hH hN),
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))⟩
  by_cases he : h₀ ≤ h
  · have hx : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have han : 0 ≤ alpha n := div_nonneg (sub_nonneg.mpr hn') (by positivity)
    exact ⟨_, Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 2^h) (-alpha n),
      Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr han), ha h he,
      budget_exponent hn ((le_of_not_ge hH).trans hu)⟩
  exact ⟨1,zero_le_one,le_rfl,input_trivial h,
    budget_trivial hn8 ((le_of_not_ge he).trans hp)⟩

theorem nu_double {a : ℕ} (ha : 1 ≤ a) :
    nu (2*a) + 1/(2*((2*a:ℕ):ℝ)) = nu a := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  unfold nu alpha
  push_cast
  field_simp
  ring

theorem prior_right (hw : ConstantBlocks) {n : ℕ} (hn : 1 ≤ n) (hp : Prior n) :
    RightFree (nu (4*n)) := by
  obtain ⟨h₀,ha⟩ := eventually_atTop.1 hp
  intro s hs hz
  have h8 : 2 ≤ 8*n := by omega
  have hs' : nu (8*n) + 1/(2*((8*n:ℕ):ℝ)) ≤ s.re := by
    rw [show 8*n = 2*(4*n) by ring,nu_double (by omega)]
    exact hs.le
  obtain ⟨M,hM⟩ := budget_failure h8 hz hs'
  obtain ⟨H,hh,hh'⟩ := hw (8*n) h8 ((M+h₀+1)*n)
  let P := H/n
  have hp' : M+h₀+1 ≤ P := (Nat.le_div_iff_mul_le hn).mpr hh
  have he : n*P+H%n = H := Nat.div_add_mod H n
  have hl : n*P ≤ H := by omega
  have hu : H ≤ 2*n*P := by
    have ht : n ≤ n*P := by simpa using Nat.mul_le_mul_left n (show 1 ≤ P by omega)
    linarith [Nat.mod_lt H hn]
  exact hM P (by omega) (budget_from_prior hn (by omega) hl hu ha hh')

theorem prior_step (hw : ConstantBlocks) {n : ℕ} (hn : 1 ≤ n) (hp : Prior n) :
    Prior (n+1) := by
  have hr := prior_right hw hn hp
  have hn4 : 2 ≤ 4*n := by omega
  have hn1 : 2 ≤ n+1 := by omega
  have hn' : nu (4*n) < nu (n+1) := by
    have ha : ((n+1:ℕ):ℝ) < ((4*n:ℕ):ℝ) := by exact_mod_cast (by omega : n+1 < 4*n)
    have h1 := alpha_complement (show 1 ≤ 4*n by omega)
    have h2 := alpha_complement (show 1 ≤ n+1 by omega)
    unfold nu
    linarith [one_div_lt_one_div_of_lt (show (0:ℝ) < 2*((n+1:ℕ):ℝ) by positivity)
      (show 2*((n+1:ℕ):ℝ) < 2*((4*n:ℕ):ℝ) by linarith)]
  have he := free_to_twoSided (nu_range hn4).1.le hr hn1 hn'
  exact he.mono fun _ ht => (WAt_iff hn1).mp (WAt_of_twoSided hn1 ht)

theorem W_of_constant_blocks (hw : ConstantBlocks) : W := by
  have h : ∀ n : ℕ, Prior (n+1) := by
    intro n
    induction n with
    | zero => exact prior_one
    | succ n ih => exact prior_step hw (by omega) ih
  intro m hm
  have hp : Prior m := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using h (m-1)
  obtain ⟨H,hH⟩ := eventually_atTop.1 hp
  exact ⟨max H 1,le_max_right _ _,fun k hk =>
    (WAt_iff hm).mpr (hH k ((le_max_left _ _).trans hk))⟩

theorem constant_blocks_iff_RH : ConstantBlocks ↔ RiemannHypothesis := by
  refine ⟨fun h => RH_of_W (W_of_constant_blocks h),?_⟩
  intro hr m hm M
  obtain ⟨H,_,hH⟩ := W_of_RH hr m hm
  exact ⟨max M H,le_max_left _ _,fun k hk _ => hH k ((le_max_right _ _).trans hk)⟩

#check prior_right
#check W_of_constant_blocks
#check constant_blocks_iff_RH
#print axioms budget_from_prior
#print axioms prior_right
#print axioms prior_step
#print axioms W_of_constant_blocks
#print axioms constant_blocks_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset

theorem mesh_decay (q : ℕ) (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    {l : ℝ} (hl : 0 < l) (lo : l ≤ r^q) (ne : 1-r^q ≠ 0) (k : ℕ) :
    ∀ n, |1 - kernel q r (k+1) n| ≤ l⁻¹ * (1-l)^k := by
  have hl' : l ≤ 1 := lo.trans (pow_le_one₀ hr hr'.le)
  have hL : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl'
  have hU : den q r ≤ (q:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range q, (1:ℝ) := sum_le_sum fun _ _ => pow_le_one₀ hr hr'.le
      _ = _ := by simp
  have hD : (q:ℝ) * l ≤ den q r := by
    calc
      _ = ∑ _j ∈ range q, l := by simp
      _ ≤ _ := sum_le_sum fun _ hj =>
        lo.trans (pow_le_pow_of_le_one hr hr'.le (mem_range.mp hj).le)
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hd : 0 < den q r := lt_of_lt_of_le (by positivity) hD
  induction k with
  | zero =>
    intro n
    rw [pow_zero,mul_one]
    have non (i : ℕ) : 0 ≤ kernel q r 0 i := by
      simp only [kernel,grid]
      split <;> positivity
    have ha : 0 ≤ kernel q r 1 n := by
      apply le_of_mul_le_mul_left _ hd
      rw [mul_zero,normalized q r ne 0]
      exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr _) (non _)
    have hb : kernel q r 1 n ≤ l⁻¹ := by
      apply le_of_mul_le_mul_left _ hd
      rw [normalized q r ne 0,← div_eq_mul_inv, le_div_iff₀ hl]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hl.le) hD
      refine le_trans ?_ (kernel_window q hq r hr' ne 0 n).le
      exact sum_le_sum fun j _ => mul_le_of_le_one_left (non _) (pow_le_one₀ hr hr'.le)
    rw [abs_le]
    constructor <;> linarith
  | succ k ih =>
    intro n
    have eq : den q r * (1 - kernel q r (k+1+1) n) =
        ∑ j ∈ range q, (r^j - l) * (1 - kernel q r (k+1) (n+j)) := by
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
      _ ≤ ∑ j ∈ range q, (r^j - l) * (l⁻¹ * (1-l)^k) := by
        apply sum_le_sum
        intro j hj
        have hh : 0 ≤ r^j - l :=
          sub_nonneg.mpr (lo.trans (pow_le_pow_of_le_one hr hr'.le (mem_range.mp hj).le))
        rw [abs_mul, abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_left (ih _) hh
      _ = (den q r - (q:ℝ)*l) * (l⁻¹ * (1-l)^k) := by
        rw [← sum_mul, sum_sub_distrib]
        simp only [sum_const, card_range, nsmul_eq_mul, den]
      _ ≤ den q r * (l⁻¹ * (1-l)^(k+1)) := by
        have hle : den q r - (q:ℝ)*l ≤ den q r * (1-l) := by
          linarith [mul_le_mul_of_nonneg_right hU hl.le]
        have hz : 0 ≤ 1-l := sub_nonneg.mpr hl'
        refine (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ l⁻¹ * (1-l)^k)).trans ?_
        exact le_of_eq (by rw [pow_succ]; ring)

#print axioms mesh_decay
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset

theorem scaled_edge (w : ℕ → ℕ → ℝ) (r v : ℝ) (N k : ℕ) (a : ℕ → ℝ) :
    edge r (fun i j => v * w i j) N k a = v * edge r w N k a := by
  induction k generalizing a with
  | zero => simp [edge]
  | succ k ih =>
    rw [edge,edge,ih]
    ring

theorem row_cost {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (N D : ℕ) (a : ℕ → ℝ) : (1-t)^D * cost t (rows D a) N ≤ cost t a N := by
  induction D generalizing a with
  | zero => simp [rows]
  | succ D ih =>
    rw [rows,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (inc a)) (sub_nonneg.mpr ht'.le)).trans
      (cost_step t ht ht' a N)

theorem mesh_edge {r t R A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hR : 0 ≤ R) (hprod : r = R*t)
    (hgap : 1-r = 2*(1-t)) (hA : 0 < A) (w : ℕ → ℕ → ℝ)
    (hw : ∀ h n, |w (h+1) n| ≤ 2*A)
    (N D k : ℕ) (a : ℕ → ℝ) :
    (1-r)^D * |edge r w N k (rows D a)| ≤
      2*A*(2:ℝ)^(D+k) * R^N * cost t a N := by
  have hb (i n : ℕ) : |A⁻¹ * w (i+1) n| ≤ 2 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hA),inv_mul_le_iff₀ hA, mul_comm A]
    exact hw i n
  have hf := edge_bound r t R hr hr' ht ht' hR hprod hgap
    (fun i j => A⁻¹ * w i j) hb N k (rows D a)
  rw [scaled_edge,abs_mul,abs_of_pos (inv_pos.mpr hA),inv_mul_le_iff₀ hA] at hf
  have hcost := cost_nn t ht (rows D a) N
  have hh : |edge r w N k (rows D a)| ≤ A*(2 * (2:ℝ)^k * R^N * cost t (rows D a) N) :=
    hf.trans (by gcongr; linarith)
  calc
    _ ≤ (1-r)^D * (A*(2 * (2:ℝ)^k * R^N * cost t (rows D a) N)) :=
      mul_le_mul_of_nonneg_left hh (pow_nonneg (sub_nonneg.mpr hr'.le) _)
    _ = 2*A*(2:ℝ)^(D+k)*R^N * ((1-t)^D * cost t (rows D a) N) := by
      rw [hgap,mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (row_cost ht ht' N D a) (by positivity)

theorem rows_add (a : ℕ → ℝ) (D k : ℕ) :
    rows k (rows D a) = rows (D+k) a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rows_step,ih,← Nat.add_assoc,rows_step a]

#print axioms mesh_edge
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset

def movedKernel (q u : ℕ) (r : ℝ) (k n : ℕ) := kernel q r k (u+n)

theorem moved_eq (q u : ℕ) (r : ℝ) (ne : 1-r^q ≠ 0) (k n : ℕ) :
    movedKernel q u r (k+1) n - r * movedKernel q u r (k+1) (n+1) =
      (1-r) * movedKernel q u r k n := by
  simpa only [movedKernel,Nat.add_assoc] using kernel_eq q r ne k (u+n)

theorem mesh_weighted (u : ℕ) {q N k : ℕ} {r M b : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hq : 0 < q) (a : ℕ → ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (size : ∀ n < N, |a n| ≤ M)
    (small : ∀ n, |1 - movedKernel q u r k n| ≤ b)
    (test : ∀ n < N, q ∣ u+n+1 → rows k a n ≤ 0) :
    (∑ n ∈ range N, r^n * a n) ≤ b * M * (1-r)⁻¹ + |edge r (movedKernel q u r) N k a| := by
  have h0 : weighted r (rows k a) (movedKernel q u r 0) N ≤ 0 := by
    apply sum_nonpos
    intro n hn
    by_cases hd : q ∣ u+n+1
    · rw [movedKernel,kernel,grid, if_pos hd]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (test n (mem_range.mp hn) hd)
    · simp [movedKernel,kernel,grid,hd]
  have h1 : weighted r a (movedKernel q u r k) N ≤ |edge r (movedKernel q u r) N k a| := by
    rw [exact_transfer r (movedKernel q u r) (moved_eq q u r (sub_ne_zero.mpr (pow_lt_one₀ hr hr' hq.ne').ne'))]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.mpr hr'.le) k) h0)).trans (le_abs_self _)
  have h2 : den N r ≤ (1-r)⁻¹ :=
    geometric_bound N _ _ hr hr' (inv_mul_cancel₀ (sub_pos.mpr hr').ne').ge
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity :
    0 ≤ b*M)) h1)
  unfold den weighted
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have ht : (1-movedKernel q u r k n) * a n ≤ b*M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (small n) (size n (mem_range.mp hn)) (abs_nonneg _) hb
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg hr n)]

theorem mesh_transfer (u : ℕ) {q h N D k : ℕ} (hq : 0 < q) (hdk : D+(k+1) = h)
    {r t R l M : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hR : 0 ≤ R) (hprod : r = R*t)
    (hgap : 1-r = 2*(1-t)) (hl : 0 < l) (lo : l ≤ r^q)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (size : ∀ n < N, |rows D a n| ≤ M)
    (test : ∀ n < N, q ∣ u+n+1 → rows h a n ≤ 0) :
    (∑ n ∈ range N, r^n * a n) ≤
      (l⁻¹ * (1-l)^k * ((1-r)^D*M)) * (1-r)⁻¹ +
       4*l⁻¹*2^h * R^N * cost t a N := by
  have hl' : l ≤ 1 := lo.trans (pow_le_one₀ hr hr'.le)
  have hL : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl'
  have hz : 0 ≤ 1-l := sub_nonneg.mpr hl'
  have ne := sub_ne_zero.mpr (pow_lt_one₀ hr hr' hq.ne').ne'
  have hb := mesh_decay q hq r hr hr' hl lo ne
  have hw (i n : ℕ) : |kernel q r (i+1) n| ≤ 2*l⁻¹ := by
    have hh := mul_le_of_le_one_right (inv_pos.mpr hl).le
      (show (1-l)^i ≤ 1 from pow_le_one₀ hz (show 1-l ≤ 1 by linarith))
    have hf := abs_le.mp ((hb i n).trans hh)
    rw [abs_le]
    constructor <;> linarith
  have h1 := mesh_edge hr hr' ht ht' hR hprod hgap (inv_pos.mpr hl)
    (fun _ _ => 1) (fun _ _ => by rw [abs_one]; linarith) N 0 D a
  rw [zero_add,pow_zero,one_mul,rows] at h1
  have h2 := mesh_edge hr hr' ht ht' hR hprod hgap (inv_pos.mpr hl)
    (movedKernel q u r) (fun i n => hw i (u+n)) N D (k+1) a
  rw [hdk] at h2
  have h3 := mesh_weighted u hr hr' hq (rows D a) hM
    (show 0 ≤ l⁻¹ * (1-l)^k by positivity) size (fun n => hb k (u+n))
    (by rw [rows_add,hdk];exact test)
  have h4 := exact_transfer r (fun _ _ => 1) (by intro i n; ring) N D a
  simp only [weighted,mul_one] at h4
  have h5 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show D ≤ h by omega)
  have hc := cost_nn t ht a N
  have h6 : |edge r (fun _ _ => 1) N D a| ≤ 2*l⁻¹ *2^h*R^N * cost t a N :=
    h1.trans (by gcongr)
  rw [h4]
  have hh := mul_le_mul_of_nonneg_left h3 (pow_nonneg (sub_nonneg.mpr hr'.le) D)
  linarith only [hh,h2,h6,le_abs_self (edge r (fun _ _ => 1) N D a)]

#print axioms moved_eq
#print axioms mesh_weighted
#print axioms mesh_transfer
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset

theorem mesh_truncate (u : ℕ) {q h N D k : ℕ} (hq : 0 < q) (hdk : D+(k+1) = h)
    {r l M : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hl : 0 < l) (lo : l ≤ r^q) (cut : (r / ((1+r)/2))^N ≤ (1/2:ℝ)^(2*h))
    (hM : 0 ≤ M) (a : ℕ → ℝ) (small : ∀ n, |a n| ≤ 1)
    (size : ∀ n < N, |rows D a n| ≤ M)
    (test : ∀ n < N, q ∣ u+n+1 → rows h a n ≤ 0) (m : ℕ) :
    (1-r) * (∑ n ∈ range (N+m), r^n * a n) ≤
      l⁻¹ * (1-l)^k * ((1-r)^D*M) + 9*l⁻¹*(1/2:ℝ)^h := by
  let t := (1+r)/2
  let R := r / t
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hR : 0 ≤ R := div_nonneg hr ht.le
  have hprod : r = R*t := (div_mul_cancel₀ r ht.ne').symm
  have hgap : 1-r = 2*(1-t) := by unfold t;ring
  have hd : 0 < 1-r := sub_pos.mpr hr'
  have hl' : l ≤ 1 := lo.trans (pow_le_one₀ hr hr'.le)
  have hL : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl'
  have hu : (2:ℝ)^h * R^N ≤ (1/2:ℝ)^h := by
    refine (mul_le_mul_of_nonneg_left cut (by positivity : 0 ≤ (2:ℝ)^h)).trans ?_
    rw [pow_mul,← mul_pow,show (2:ℝ)*(1/2)^2=1/2 by norm_num]
  have hc : (1-r) * cost t a N ≤ 2 := by
    have hp := mul_le_mul_of_nonneg_left (cost_bound N t ht.le a small) (sub_nonneg.mpr ht'.le)
    rw [geometric] at hp
    rw [hgap]
    linarith [pow_nonneg ht.le N]
  have h1 := mesh_transfer u hq hdk hr hr' ht.le ht' hR hprod hgap hl lo hM a size test
  have h2 := mul_le_mul_of_nonneg_left h1 hd.le
  rw [mul_add, mul_left_comm (1-r) _ (1-r)⁻¹,mul_inv_cancel₀ hd.ne',mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hu hc
    (mul_nonneg hd.le (cost_nn t ht.le a N)) (by positivity)) (by positivity : 0 ≤ 4*l⁻¹)
  have h4 : r^N ≤ l⁻¹ * (1/2:ℝ)^h := by
    have he : r ≤ R := hprod.le.trans (mul_le_of_le_one_right hR ht'.le)
    exact (pow_le_pow_left₀ hr he _).trans <|
      (le_mul_of_one_le_left (pow_nonneg hR _) (show (1:ℝ) ≤ 2^h from one_le_pow₀ (by norm_num))).trans <| hu.trans (le_mul_of_one_le_left (by positivity) hL)
  have h5 : (1-r)*(∑ n ∈ range m, r^(N+n)*a (N+n)) ≤ l⁻¹ * (1/2:ℝ)^h := by
    calc
      _ ≤ (1-r)*(r^N*den m r) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        unfold den
        rw [mul_sum]
        exact sum_le_sum fun n _ => by
          rw [← pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hr _) ((le_abs_self _).trans (small _))
      _ ≤ r^N := by
        rw [mul_left_comm,geometric]
        exact mul_le_of_le_one_right (pow_nonneg hr _) (sub_le_self _ (pow_nonneg hr _))
      _ ≤ _ := h4
  rw [sum_range_add,mul_add]
  linarith only [h2,h3,h5]

def excessSeq (e : ℝ) := fun n => (liouvilleSeq n - e * 1) / 2

theorem mesh_G (u : ℕ) {q h N D k : ℕ} (hq : 0 < q) (hdk : D+(k+1) = h)
    {r l M e : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hl : 0 < l) (lo : l ≤ r^q) (cut : (r / ((1+r)/2))^N ≤ (1/2:ℝ)^(2*h))
    (hM : 0 ≤ M) (he : 0 ≤ e) (he' : e ≤ 1)
    (size : ∀ n < N, |rows D (excessSeq e) n| ≤ M)
    (test : ∀ n < N, q ∣ u+n+1 → rows h liouvilleSeq n ≤ e * baseRow h n) :
    (1-r) * G r ≤ e + 2 * (l⁻¹ * (1-l)^k * ((1-r)^D*M) + 9*l⁻¹*(1/2:ℝ)^h) := by
  have hb (n : ℕ) : |excessSeq e n| ≤ 1 := by
    have hh := abs_le.mp (liouville_size n)
    rw [excessSeq,abs_le]
    constructor <;> linarith
  have hs : ∀ n < N, q ∣ u+n+1 → rows h (excessSeq e) n ≤ 0 := by
    intro n hn hd
    unfold excessSeq
    rw [shift_rows h liouvilleSeq (fun _ => 1) e]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (test n hn hd)) (by norm_num)
  apply le_of_tendsto ((geometric_liouville hr hr').hasSum.tendsto_sum_nat.const_mul (1-r))
  refine Filter.eventually_atTop.2 ⟨N,fun m hm => ?_⟩
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hi := mesh_truncate u hq hdk hr hr' hl lo cut hM _ hb size hs v
  have hd := mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hr (N+v))) he
  rw [← geometric] at hd
  have eq : (∑ n ∈ range (N+v), r^n * liouvilleSeq n) =
      2 * (∑ n ∈ range (N+v), r^n * excessSeq e n) + e * den (N+v) r := by
    unfold den
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold excessSeq
    ring
  rw [eq]
  linarith only [hi,hd]

#print axioms mesh_truncate
#print axioms mesh_G
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Filter

def ShortAt (m L h : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ h / L →
    rows h liouvilleSeq (j*2^h-1) ≤
      ((2:ℝ)^h)^(-alpha m) * baseRow h (j*2^h-1)

def ShortOften (m L : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ h ≥ k, h ≤ k+L ∧ ShortAt m L h

def GridAt (m L h : ℕ) : Prop :=
  ∃ q u : ℕ, 0 < q ∧ q ≤ L*2^h ∧
    ∀ n < 2^h*(h/L), q ∣ u+n+1 →
      rows h liouvilleSeq n ≤ ((2:ℝ)^h)^(-alpha m) * baseRow h n

def GridOften (m L : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ h ≥ k, h ≤ k+L ∧ GridAt m L h

theorem mesh_choice {m L : ℕ} (hw : GridOften m L)
    {A : ℝ} (hA : 0 < A) (M : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d →
      ∃ h ≥ M, GridAt m L h ∧ A ≤ (2:ℝ)^h * x ∧ (2:ℝ)^h * x ≤ 2^(L+1)*A := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.1 hw
  refine ⟨A / (2:ℝ)^(K+M),by positivity,?_⟩
  intro x hx hd
  have ex : ∃ n : ℕ, A ≤ (2:ℝ)^n*x := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A/x) (show (1:ℝ) < 2 by norm_num)
    exact ⟨n,((div_lt_iff₀ hx).mp hn).le⟩
  let k := Nat.find ex
  have hk : A ≤ (2:ℝ)^k*x := Nat.find_spec ex
  have hl : K+M < k := by
    by_contra! h
    have hn := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) h) hx.le
    rw [lt_div_iff₀ (by positivity)] at hd
    linarith
  have hu : (2:ℝ)^k*x ≤ 2*A := by
    have he : ¬ A ≤ (2:ℝ)^(k-1)*x := Nat.find_min ex (show k-1 < k by omega)
    calc
      _ = 2 * ((2:ℝ)^(k-1)*x) := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by linarith
  obtain ⟨h,hk',hh,hs⟩ := hK k (by omega)
  refine ⟨h,by omega,hs,hk.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hk') hx.le),?_⟩
  calc
    _ ≤ (2:ℝ)^(k+L)*x := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh) hx.le
    _ = 2^L * ((2:ℝ)^k*x) := by rw [pow_add]; ring
    _ ≤ 2^L * (2*A) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem mesh_samples {m L h : ℕ} (hs : ShortAt m L h) :
    ∀ n < (2^h)*(h/L), 2^h ∣ n+1 →
       rows h liouvilleSeq n ≤ ((2:ℝ)^h)^(-alpha m) * baseRow h n := by
  intro n hn hd
  obtain ⟨j,hj⟩ := hd
  have hj0 : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega,mul_zero] at hj
    omega
  have hj1 : j ≤ h/L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^h)
    rw [← hj]
    omega
  have he : j*2^h-1 = n := by rw [mul_comm]; omega
  simpa only [he] using hs j hj0 hj1

theorem ShortOften.grid {m L : ℕ} (hw : ShortOften m L) (hl : 1 ≤ L) :
    GridOften m L := by
  filter_upwards [hw] with k hk
  obtain ⟨h,hh,hle,hs⟩ := hk
  refine ⟨h,hh,hle,2^h,0,by positivity, Nat.le_mul_of_pos_left _ hl,?_⟩
  simpa only [zero_add] using mesh_samples hs

theorem mesh_cutoff {x : ℝ} {h L : ℕ} (hL : 1 ≤ L) (hh : 2*L ≤ h)
    (hA : 8*(L:ℝ) ≤ (2:ℝ)^h * x) :
    (Real.exp (-x) / ((1+Real.exp (-x))/2))^(2^h*(h/L)) ≤ (1/2:ℝ)^(2*h) := by
  have he : Real.exp (-x) / ((1+Real.exp (-x))/2) ≤ Real.exp (-x/2) := by
    rw [div_le_iff₀ (by positivity)]
    have ha : Real.exp (-x/2)*Real.exp (-x/2) = Real.exp (-x) := by
      rw [← Real.exp_add,show -x/2 + -x/2 = -x by ring]
    have hb := mul_nonneg (Real.exp_pos (-x/2)).le (sq_nonneg (1-Real.exp (-x/2)))
    nlinarith [congrArg (fun y : ℝ => Real.exp (-x/2)*y) ha]
  have hn : h ≤ (h/L)*(2*L) := by
    have h1 : L ≤ h/L*L := by
      simpa using Nat.mul_le_mul_right L ((Nat.le_div_iff_mul_le hL).mpr
        (show 1*L ≤ h by omega))
    have h2 := Nat.div_add_mod h L
    have h3 := Nat.mod_lt h hL
    rw [Nat.mul_comm L (h/L)] at h2
    rw [show h/L * (2*L) = 2*(h/L*L) by ring]
    omega
  have hn' : (h:ℝ) ≤ ((h/L:ℕ):ℝ)*(2*(L:ℝ)) := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul, ← Real.rpow_natCast (1/2:ℝ) (2*h),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),Real.log_div (by norm_num) (by norm_num),
    Real.log_one,Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) (h/L)),
    mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) h)]

#print axioms ShortOften.grid
#print axioms mesh_choice
#print axioms mesh_cutoff
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset

def SmoothPrior (σ : ℝ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    |rows (d+1) liouvilleSeq n| ≤ C * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ

theorem mesh_base (d n : ℕ) : baseRow d n ≤ ((n:ℝ)+1)^d := by
  induction d generalizing n with
  | zero => simp [baseRow,rows]
  | succ d ih =>
    rw [baseRow,rows_step,inc,pref]
    calc
      _ ≤ ∑ _j ∈ range (n+1), ((n:ℝ)+1)^d := by
        apply sum_le_sum
        intro j hj
        refine (ih j).trans ?_
        have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        gcongr
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,pow_succ']

theorem smooth_prior_one : SmoothPrior 1 := by
  refine ⟨0,1,by norm_num,fun n => ?_⟩
  simp only [one_mul,pow_zero,Real.rpow_one,rows,inc,pref]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (n+1), (1:ℝ) := sum_le_sum fun j _ => liouville_size j
    _ = _ := by simp

theorem mesh_excess (d : ℕ) {C σ : ℝ} (hC : 0 < C)
    (hf : ∀ n : ℕ, |rows (d+1) liouvilleSeq n| ≤
      C * ((n:ℝ)+1)^d * ((n:ℝ)+1)^σ)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) {e q H : ℝ} (he : 0 ≤ e)
    (heq : e ≤ q^(σ-1)) (hq : 0 < q) (hH : 1 ≤ H) {n : ℕ} (hn : (n:ℝ)+1 ≤ H*q) :
    |rows (d+1) (excessSeq e) n| ≤ (C+1) * (H*q)^(d+1) * q^(σ-1) := by
  have hH0 : 0 < H := by linarith
  have h1 : ((n:ℝ)+1)^σ ≤ H * q^σ := by
    refine (Real.rpow_le_rpow (by positivity) hn hs).trans ?_
    rw [Real.mul_rpow hH0.le hq.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hH hs') (by positivity)
  have h2 : |rows (d+1) liouvilleSeq n| ≤ C * (H*q)^(d+1) * q^(σ-1) := by
    refine (hf n).trans ?_
    calc
      _ ≤ C * (H*q)^d * (H*q^σ) := by gcongr
      _ = _ := by rw [Real.rpow_sub_one hq.ne',pow_succ];field_simp
  have h3 : |e * rows (d+1) (fun _ => 1) n| ≤ (H*q)^(d+1) * q^(σ-1) := by
    change |e * baseRow (d+1) n| ≤ _
    rw [abs_of_nonneg (mul_nonneg he (baseRow_pos _ _).le),mul_comm e]
    exact mul_le_mul ((mesh_base _ _).trans (pow_le_pow_left₀ (by positivity) hn _))
      heq he (by positivity)
  unfold excessSeq
  rw [shift_rows (d+1) liouvilleSeq (fun _ => 1) e,abs_div,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  have hb := abs_le.mp h2
  have hd := abs_le.mp h3
  have hh : 0 ≤ (C+1) * (H*q)^(d+1) * q^(σ-1) := by positivity
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith only [hb,hd,hh]

#print axioms smooth_prior_one
#print axioms mesh_excess
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Filter
open scoped Topology

theorem mesh_gain_exists {l : ℝ} (hl : 0 < l) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/8 ∧ 1-l ≤ (2:ℝ)^(-(2*u)) := by
  have ht : Continuous (fun z : ℝ => (2:ℝ)^(-(2*z))) := by fun_prop (disch := norm_num)
  have h : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 1-l < (2:ℝ)^(-(2*z)) :=
    (ht.continuousAt.continuousWithinAt.tendsto).eventually
      (lt_mem_nhds (by simp; linarith : 1-l < (2:ℝ)^(-(2*(0:ℝ)))))
  have h' : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z < 1/8 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨u,hu,ha,hb⟩ := (hp.and (h.and h')).exists
  exact ⟨u,hu,hb.le,ha.le⟩

theorem mesh_gain {l u σ τ C : ℝ} (hl : 0 < l) (hl' : l ≤ 1)
    (hu : 0 < u) (hu' : u ≤ 1/8) (hz : 1-l ≤ (2:ℝ)^(-(2*u)))
    (hσ : 1/2 ≤ σ) (hτ : σ ≤ τ+u) (hC : 0 < C) (D : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ k : ℕ, D+(k+1)=h →
      2 * (l⁻¹ * (1-l)^k * (C * (h:ℝ)^D * ((2:ℝ)^h)^(σ-1)) +
       9*l⁻¹*(1/2:ℝ)^h) ≤ ((2:ℝ)^h)^(τ-1) := by
  let B := (2:ℝ)^(2*u*((D:ℝ)+1))
  have hB : 0 < B := by unfold B;positivity
  have hz0 : 0 ≤ 1-l := sub_nonneg.mpr hl'
  filter_upwards [exp_absorb D (2*l⁻¹*B*C + 18*l⁻¹) hu, eventually_ge_atTop 1] with h hp h1
  intro k hdk
  have hq : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hq0 : (0:ℝ) < 2^h := by positivity
  have hk : (1-l)^k ≤ B * ((2:ℝ)^h)^(-(2*u)) := by
    refine (pow_le_pow_left₀ hz0 hz k).trans ?_
    unfold B
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast_mul
      (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ)<2),← hdk]
    push_cast
    exact le_of_eq (by ring_nf)
  have hf : (1/2:ℝ)^h ≤ (h:ℝ)^D * ((2:ℝ)^h)^(σ-1-2*u) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by exact_mod_cast h1 : (1:ℝ) ≤ h)))
    rw [one_div,inv_pow,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  calc
    _ ≤ 2 * (l⁻¹ * (B * ((2:ℝ)^h)^(-(2*u))) *
        (C * (h:ℝ)^D * ((2:ℝ)^h)^(σ-1)) +
        9*l⁻¹*((h:ℝ)^D * ((2:ℝ)^h)^(σ-1-2*u))) := by gcongr
    _ = (2*l⁻¹*B*C + 18*l⁻¹) * (h:ℝ)^D * ((2:ℝ)^h)^(σ-1-2*u) := by
      rw [sub_eq_add_neg (σ-1), Real.rpow_add hq0];ring
    _ ≤ ((2:ℝ)^h)^u * ((2:ℝ)^h)^(σ-1-2*u) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hq0]
      exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

#print axioms mesh_gain_exists
#print axioms mesh_gain
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter DyadicCheck

theorem mesh_level {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L)
    {U u σ τ : ℝ} (hU : 0 < U)
    (hu : 0 < u) (hu' : u ≤ 1/8) (hz : 1-Real.exp (-(U*L)) ≤ (2:ℝ)^(-(2*u)))
    (hs : nu m ≤ σ) (hs' : σ ≤ 1) (hτ : σ ≤ τ+u) (hp : SmoothPrior σ) :
    ∀ᶠ h : ℕ in atTop, GridAt m L h → ∀ x : ℝ, 0 < x →
      8*(L:ℝ) ≤ (2:ℝ)^h*x → (2:ℝ)^h*x ≤ U →
      (1-Real.exp (-x))*G (Real.exp (-x)) ≤
        ((2:ℝ)^h)^(-alpha m) + ((2:ℝ)^h)^(τ-1) := by
  obtain ⟨d,C,hC,hf⟩ := hp
  let l := Real.exp (-(U*L))
  have hl : 0 < l := Real.exp_pos _
  have hl' : l ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hs0 : 1/2 ≤ σ := (nu_range hm).1.le.trans hs
  have hg := mesh_gain hl hl' hu hu' hz hs0 hτ
    (show 0 < (C+1) * U^(d+1) by positivity) (d+1)
  filter_upwards [hg,eventually_ge_atTop (2*L+d+2)] with h hgain hh
  intro htest x hx hA hB
  let q := (2:ℝ)^h
  let r := Real.exp (-x)
  let M := (C+1) * ((h:ℝ)*q)^(d+1) * q^(σ-1)
  have hH : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hq0 : 0 < q := by linarith
  have he : q^(-alpha m) ≤ q^(σ-1) :=
    Real.rpow_le_rpow_of_exponent_le hq (by unfold nu at hs;linarith)
  have he' : q^(-alpha m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr (alpha_range hm).1.le)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 : 0 ≤ 1-r := sub_nonneg.mpr hr'.le
  obtain ⟨Q,v,hQ,hQ',hsamp⟩ := htest
  have hlo : l ≤ r^Q := by
    unfold l r
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hQx : (Q:ℝ) ≤ L*(2:ℝ)^h := by exact_mod_cast hQ'
    linarith only [mul_le_mul_of_nonneg_right hQx hx.le,
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) L)]
  have hsize (n : ℕ) (hn : n < 2^h*(h/L)) :
      |rows (d+1) (excessSeq (q^(-alpha m))) n| ≤ M := by
    apply mesh_excess d hC hf (by linarith) hs' (by positivity) he hq0 hH
    have hn' : n+1 ≤ h * 2^h := by
      rw [Nat.mul_comm h]
      exact Nat.le_trans hn (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
    unfold q
    exact_mod_cast hn'
  have hMx : (1-r)^(d+1) * M ≤
      ((C+1)*U^(d+1)) * (h:ℝ)^(d+1) * q^(σ-1) := by
    have hq1 : (1-r)*q ≤ U := by
      have hx' : 1-r ≤ x := by unfold r; linarith [Real.add_one_le_exp (-x)]
      exact (mul_le_mul_of_nonneg_right hx' hq0.le).trans (by rw [mul_comm];exact hB)
    calc
      _ = ((C+1)*((1-r)*q)^(d+1)) * (h:ℝ)^(d+1) * q^(σ-1) := by
        unfold M
        rw [mul_pow,mul_pow];ring
      _ ≤ _ := by gcongr
  let k := h-(d+1)-1
  have hdk : d+1+(k+1)=h := by unfold k;omega
  have hm' : 0 ≤ M := by unfold M; positivity
  have hb := mesh_G v hQ hdk hr.le hr' hl hlo
    (mesh_cutoff hL (by omega) hA) hm' (by positivity) he' hsize hsamp
  refine hb.trans (add_le_add (le_refl _) (le_trans ?_ (hgain k hdk)))
  have hz0 : 0 ≤ 1-l := sub_nonneg.mpr hl'
  gcongr

#print axioms mesh_level
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem mesh_near {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : GridOften m L)
    {A u σ τ : ℝ} (hA : 8*(L:ℝ) ≤ A)
    (hu : 0 < u) (hu' : u ≤ 1/8) (hz : 1-Real.exp (-(2^(L+1)*A*L)) ≤ (2:ℝ)^(-(2*u)))
    (hs : nu m ≤ σ) (hs' : σ ≤ 1) (hτ : σ ≤ τ+u) (ht : nu m ≤ τ) (ht' : τ < 1)
    (hp : SmoothPrior σ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d → F x ≤ 4*A^(τ-1)*x^(-τ) := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ha : 0 < A := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (mesh_level hm hL
    (show 0 < (2:ℝ)^(L+1)*A by positivity) hu hu' hz hs hs' hτ hp)
  obtain ⟨d,hd,hc⟩ := mesh_choice hw ha M
  refine ⟨min d (1/4),by positivity,?_⟩
  intro x hx hx'
  obtain ⟨h,hh,hS,hl,hu⟩ := hc x hx (lt_min_iff.mp hx').1
  let r := Real.exp (-x)
  let q := (2:ℝ)^h
  have h1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hq : 0 < q := by linarith
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hl' : 3/4 ≤ r := by
    unfold r
    linarith [Real.add_one_le_exp (-x),(lt_min_iff.mp hx').2]
  have gap : x/2 ≤ 1-r := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hr.le
    unfold r at *
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h2
    nlinarith [mul_le_mul_of_nonneg_right hl' hx.le]
  have h3 := hM h hh hS x hx (hA.trans hl) hu
  have h4 : q^(-alpha m) ≤ q^(τ-1) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by unfold nu at ht; linarith)
  have h5 : (1-r)*G r ≤ 2*q^(τ-1) := by linarith only [h3,h4]
  have h6 : q^(τ-1) ≤ A^(τ-1)*x^(-τ)*x := by
    have hh : A/x ≤ q := (div_le_iff₀ hx).mpr hl
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hh (by linarith : τ-1 ≤ 0)).trans ?_
    rw [Real.div_rpow ha.le hx.le,div_eq_mul_inv,← Real.rpow_neg hx.le,
      show -(τ-1) = -τ+1 by ring,Real.rpow_add_one hx.ne',mul_assoc]
  have h7 : G r ≤ 4*A^(τ-1)*x^(-τ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
    linarith only [h5,h6,mul_le_mul_of_nonneg_right gap
      (show 0 ≤ A^(τ-1)*x^(-τ) by positivity)]
  exact (mul_le_mul_of_nonneg_left h7 hr.le).trans (mul_le_of_le_one_left (by positivity) hr'.le)

theorem mesh_free {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : GridOften m L)
    {A u σ τ : ℝ} (hA : 8*(L:ℝ) ≤ A)
    (hu : 0 < u) (hu' : u ≤ 1/8) (hz : 1-Real.exp (-(2^(L+1)*A*L)) ≤ (2:ℝ)^(-(2*u)))
    (hs : nu m ≤ σ) (hs' : σ ≤ 1) (hτ : σ ≤ τ+u) (ht : nu m ≤ τ) (ht' : τ < 1)
    (hp : SmoothPrior σ) : RightFree τ := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ha : 0 < A := by linarith
  obtain ⟨d,hd,hf⟩ := mesh_near hm hL hw hA hu hu' hz hs hs' hτ ht ht' hp
  let C := 4*A^(τ-1) + d^(τ-1)
  have hC : 0 < C := by unfold C; positivity
  have h0 : 0 < 1-τ := by linarith
  have h1 : 1-τ < 1/2 := by linarith [(nu_range hm).1]
  have hg (x : ℝ) (hx : 0 < x) : F x ≤ C * x^(1-τ-1) := by
    unfold C
    rw [show 1-τ-1 = -τ by ring,add_mul]
    by_cases he : x < d
    · exact (hf x hx he).trans (le_add_of_nonneg_right (by positivity))
    refine ((le_abs_self _).trans (F_envelope hx)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hq := Real.rpow_le_rpow_of_nonpos hd (le_of_not_gt he) (by linarith : τ-1 ≤ 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ x^(-τ)))
    rw [← Real.rpow_add hx,show τ-1 + -τ = -1 by ring,Real.rpow_neg_one, one_div]
  intro s hs
  exact right_of_V h0 h1.le (V_of_one_sided h0 h1 hC hg) s (by linarith)

#print axioms mesh_near
#print axioms mesh_free
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter
open scoped Topology

theorem prior_advance {b u : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hu : 0 < u) (hf : RightFree b) :
    ∃ σ : ℝ, b ≤ σ ∧ σ ≤ 1 ∧ σ ≤ b + u/2 ∧ SmoothPrior σ := by
  by_cases h : 1 ≤ b + u/2
  · exact ⟨1,hb',le_rfl,h,smooth_prior_one⟩
  exact ⟨b+u/2,by linarith,by linarith,le_rfl,
    fixed_row hb hf (by linarith) (by linarith)⟩

theorem grid_right {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : GridOften m L) :
    RightFree (nu m) := by
  obtain ⟨u,hu,hu',hz⟩ :=
    mesh_gain_exists (Real.exp_pos (-((2:ℝ)^(L+1)*(8*(L:ℝ))*L)))
  have hm' := nu_range hm
  have step : ∀ n : ℕ, RightFree (max (nu m) (1-(n:ℝ)*u/2)) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      exact riemannZeta_ne_zero_of_one_le_re (by
        have ht := (le_max_right _ _).trans hs.le
        norm_num at ht
        exact ht)
    | succ n ih =>
      let b := max (nu m) (1-(n:ℝ)*u/2)
      let τ := max (nu m) (1-((n+1:ℕ):ℝ)*u/2)
      have hb : nu m ≤ b := le_max_left _ _
      have hb' : b ≤ 1 := max_le hm'.2.le (sub_le_self _ (by positivity))
      have ht : nu m ≤ τ := le_max_left _ _
      have ht' : τ < 1 := max_lt hm'.2 (sub_lt_self _ (by positivity))
      have hd : b ≤ τ + u/2 := by
        refine max_le (by linarith) ?_
        have hh : 1-((n+1:ℕ):ℝ)*u/2 ≤ τ := le_max_right _ _
        rw [Nat.cast_succ] at hh
        linarith
      obtain ⟨σ,hs,hs',hδ,hp⟩ := prior_advance (hm'.1.le.trans hb) hb' hu ih
      exact mesh_free hm hL hw le_rfl hu hu' hz (hb.trans hs) hs' (by linarith)
        ht ht' hp
  obtain ⟨n,hn⟩ := exists_nat_gt (2/u)
  rw [div_lt_iff₀ hu] at hn
  have he : 1-(n:ℝ)*u/2 ≤ nu m := by linarith
  simpa only [max_eq_left he] using step n

theorem grid_small {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : GridOften m L)
    {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d → F x ≤ c*x^(-nu m) := by
  have hm' := nu_range hm
  have ht : Tendsto (fun A : ℝ => 4 * A^(nu m-1)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (by linarith : 0 < 1-nu m)).const_mul (4:ℝ)
  obtain ⟨A,hA,hc'⟩ := ((eventually_ge_atTop (8*(L:ℝ))).and
    (ht.eventually (gt_mem_nhds hc))).exists
  obtain ⟨u,hu,hu',hz⟩ := mesh_gain_exists (Real.exp_pos (-((2:ℝ)^(L+1)*A*L)))
  obtain ⟨σ,hs,hs',hδ,hp⟩ := prior_advance hm'.1.le hm'.2.le hu (grid_right hm hL hw)
  obtain ⟨d,hd,hf⟩ := mesh_near hm hL hw hA hu hu' hz hs hs' (by linarith)
    le_rfl hm'.2 hp
  exact ⟨d,hd,fun x hx he => (hf x hx he).trans
    (mul_le_mul_of_nonneg_right hc'.le (by positivity))⟩

theorem short_right {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : ShortOften m L) :
    RightFree (nu m) := grid_right hm hL (hw.grid hL)

theorem short_small {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : ShortOften m L)
    {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d → F x ≤ c*x^(-nu m) :=
  grid_small hm hL (hw.grid hL) hc

def SparseWindows : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ L : ℕ, 1 ≤ L ∧ ShortOften m L

theorem W_of_sparse_windows (hw : SparseWindows) : W := by
  intro m hm
  obtain ⟨L,hL,ht⟩ := hw (2*m) (by omega)
  have hf := short_right (show 2 ≤ 2*m by omega) hL ht
  have hn : nu (2*m) < nu m := by
    have hh := nu_double (show 1 ≤ m by omega)
    linarith [show (0:ℝ) < 1/(2*((2*m:ℕ):ℝ)) by positivity]
  obtain ⟨H,hH⟩ := eventually_atTop.1 (free_to_twoSided
    (nu_range (show 2 ≤ 2*m by omega)).1.le hf hm hn)
  exact ⟨max H 1,le_max_right _ _,fun h hh => WAt_of_twoSided hm (hH h
    ((le_max_left _ _).trans hh))⟩

theorem sparse_windows_iff_RH : SparseWindows ↔ RiemannHypothesis := by
  refine ⟨fun h => RH_of_W (W_of_sparse_windows h),?_⟩
  intro hr m hm
  obtain ⟨H,_,hH⟩ := W_of_RH hr m hm
  refine ⟨1,le_rfl,eventually_atTop.2 ⟨H,fun k hk =>
    ⟨k,le_rfl,by omega,fun j hj hj' => ?_⟩⟩⟩
  rw [Nat.div_one] at hj'
  exact (WAt_iff hm).mp (hH k hk) j hj (by omega)

#check short_right
#check short_small
#check W_of_sparse_windows
#check sparse_windows_iff_RH

#print axioms grid_right
#print axioms grid_small
#print axioms short_right
#print axioms short_small
#print axioms W_of_sparse_windows
#print axioms sparse_windows_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset

structure UpperProfile (w : ℝ → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 < t → 0 ≤ w t
  large : ∀ t : ℝ, 1 ≤ t → 1 ≤ w t
  bound : ∀ t : ℝ, 0 < t → |K t| ≤ w t
  rise : ∀ x t : ℝ, 1 ≤ x → 0 < t → x * (V (x*t) - V ((x+1)*t)) ≤ w (x*t)
  scale : ∀ x t : ℝ, 1 ≤ x → 0 < t → w (x*t)/(x*(x+1)) ≤ w t * major x

theorem profile_gap {w : ℝ → ℝ} (p : UpperProfile w) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (hn : 1 ≤ n) (hv : V (n*t) ≤ 55 * w (n*t)) :
    gap t n ≤ 56*w t * major n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h1 := p.rise _ t hn' ht
  have h2 := p.scale _ t hn' ht
  unfold gap U
  rw [Nat.cast_add,Nat.cast_one,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 56))
  field_simp
  rw [mul_comm t ((n:ℝ)+1)]
  linarith

theorem profile_upper {w : ℝ → ℝ} (p : UpperProfile w) {t : ℝ} (ht : 0 < t) :
    V t ≤ 55 * w t := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/t) (show (1:ℝ)<2 by norm_num)
  rw [div_lt_iff₀ ht] at hk
  induction k generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hk
    have hh := ((le_abs_self _).trans (V_envelope ht)).trans ((div_le_one ht).mpr hk.le)
    linarith [p.large t hk.le]
  | succ k ih =>
    have hn (i : ℕ) : gap t (2*i+2) ≤ 56*w t * major ((2*i+2:ℕ):ℝ) := by
      apply profile_gap p ht _ (by omega)
      have hb : (2:ℝ) ≤ ((2*i+2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ 2*i+2)
      apply ih (by positivity)
      rw [pow_succ,mul_assoc] at hk
      exact hk.trans_le <| mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb ht.le) (by positivity)
    have he := major_HasSum (mul_nonneg (by norm_num) (p.nonneg t ht)) (gap_sums ht).2 hn
    linarith [(abs_le.mp (p.bound t ht)).2]

theorem profile_both {w : ℝ → ℝ} (p : UpperProfile w) {t : ℝ} (ht : 0 < t) :
    |V t| ≤ 111 * w t := by
  have hfirst : gap t 1 ≤ (V t+w t)/2 := by
    have hh := p.rise 1 t le_rfl ht
    norm_num [gap,U] at hh ⊢
    linarith
  have hsum : HasSum (fun j : ℕ => gap t (2*(j+1)+1)) (K t-gap t 1) := by
    simpa only [sum_range_one,mul_zero,zero_add] using
      (hasSum_nat_add_iff' (f := fun i => gap t (2*i+1)) 1).mpr (gap_sums ht).1
  have hw := p.nonneg t ht
  have hn (i : ℕ) : gap t (2*(i+1)+1) ≤ 56*w t * major ((2*i+2:ℕ):ℝ) := by
    have hi : 1 ≤ 2*(i+1)+1 := by omega
    refine (profile_gap p ht _ hi (profile_upper p (by positivity))).trans ?_
    have hn' : ((2*i+2:ℕ):ℝ) ≤ ((2*(i+1)+1:ℕ):ℝ) := by
      exact_mod_cast (by omega : 2*i+2 ≤ 2*(i+1)+1)
    exact mul_le_mul_of_nonneg_left (major_mono (by positivity) hn') (by positivity)
  have he := major_HasSum (by positivity : 0 ≤ 56*w t) hsum hn
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (p.bound t ht)).1,profile_upper p ht]

#print axioms profile_upper
#print axioms profile_both
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real

theorem power_profile {a b A B : ℝ} (ha' : a ≤ 1/2)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hA : 0 < A) (hB : 1 ≤ B)
    (hk : ∀ t : ℝ, 0 < t → |K t| ≤ B * t^b)
    (hf : ∀ t : ℝ, 0 < t → F t ≤ A*a*t^(a-1) + B*b*t^(b-1)) :
    UpperProfile (fun t => A*t^a + B*t^b) := by
  have hB0 : 0 < B := by linarith
  refine ⟨fun t ht => by positivity,?_,?_,?_,?_⟩
  · intro t ht
    have ht' : 0 < t := by linarith
    exact le_add_of_nonneg_of_le (by positivity)
      (one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow ht hb.le))
  · intro t ht
    exact (hk t ht).trans (le_add_of_nonneg_left (by positivity))
  · have hd (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun u : ℝ => V u + A*u^a + B*u^b)
        (-F x + A*a*x^(a-1) + B*b*x^(b-1)) x := by
      have h := ((hasDerivAt_V hx).add
        ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).const_mul A)).add
        ((Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul B)
      rwa [← mul_assoc,← mul_assoc] at h
    have hm : MonotoneOn (fun x : ℝ => V x + A*x^a + B*x^b) (Set.Ioi 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun x => -F x + A*a*x^(a-1) + B*b*x^(b-1))
        (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
      intro x hx
      linarith [hf x (interior_subset hx)]
    intro x t hx ht
    have hx' : 0 < x := by linarith
    have he := hm (show x*t ∈ Set.Ioi (0:ℝ) from mul_pos hx' ht)
      (show (x+1)*t ∈ Set.Ioi (0:ℝ) from mul_pos (by linarith) ht)
      (show x*t ≤ (x+1)*t by linarith)
    have hp (c : ℝ) (hc : c ≤ 1/2) :
        x * (((x+1)*t)^c - (x*t)^c) ≤ (x*t)^c := by
      rw [Real.mul_rpow (by positivity : 0 ≤ x+1) ht.le,Real.mul_rpow hx'.le ht.le,
        ← sub_mul,← mul_assoc]
      have hh := pow_rise (show c ≤ 1 by linarith) hx'
      rw [le_div_iff₀ hx',mul_comm] at hh
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he hx'.le,mul_le_mul_of_nonneg_left (hp a ha') hA.le,
      mul_le_mul_of_nonneg_left (hp b hb') hB0.le]
  · intro x t hx ht
    have hx0 : 0 < x := by linarith
    rw [Real.mul_rpow hx0.le ht.le,Real.mul_rpow hx0.le ht.le,add_div,add_mul]
    have hp (c D : ℝ) (hc : c ≤ 1/2) (hD : 0 < D) :
        D * (x^c * t^c)/(x*(x+1)) ≤ D*t^c*major x := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (major_pow hc hx)
        (by positivity : 0 ≤ D*t^c))
      exact le_of_eq (by ring)
    exact add_le_add (hp a A ha' hA) (hp b B hb' hB0)

theorem profile_two_powers {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b < 1/2)
    (hsmall : ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d →
      F t ≤ c * t^(a-1)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → |V t| ≤ e*t^a + C*t^b := by
  have hb := ha.trans hab
  let A := e/111
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨δ,hδ,hf⟩ := hsmall (A*a) (by positivity)
  obtain ⟨D,hD,hk⟩ := K_bound hb hb'
  let B := 1 + D + δ^(-b)/b
  have hg : 0 < δ^(-b)/b := by positivity
  have hB : 1 ≤ B := by unfold B;linarith
  have hB0 : 0 < B := by linarith
  have hk' (t : ℝ) (ht : 0 < t) : |K t| ≤ B * t^b :=
    (hk t ht).trans (mul_le_mul_of_nonneg_right (by unfold B;linarith) (by positivity))
  have hf' (t : ℝ) (ht : 0 < t) : F t ≤ A*a*t^(a-1) + B*b*t^(b-1) := by
    by_cases h : t < δ
    · exact (hf t ht h).trans (le_add_of_nonneg_right (by positivity))
    have hp : t^(-b) ≤ B*b := by
      refine (Real.rpow_le_rpow_of_nonpos hδ (le_of_not_gt h) (neg_nonpos.mpr hb.le)).trans ?_
      rw [← div_le_iff₀ hb]
      unfold B
      linarith
    refine ((le_abs_self _).trans (F_envelope ht)).trans (le_trans ?_
      (le_add_of_nonneg_left (by positivity)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ t^(b-1)))
    rw [← Real.rpow_add ht,show -b+(b-1)=-1 by ring,Real.rpow_neg_one,one_div]
  have hp := power_profile (by linarith) hb hb'.le hA hB hk' hf'
  refine ⟨111*B,by linarith,fun t ht => (profile_both hp ht).trans ?_⟩
  unfold A
  exact le_of_eq (by ring)

#print axioms power_profile
#print axioms profile_two_powers
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set MeasureTheory Filter

def topMass : ℝ := ∫ t in Ioi (1:ℝ), t^(-(3/2:ℝ))

theorem profile_mass {a : ℝ} (ha : -1 < a) :
    ∫ t in Ioc (0:ℝ) 1, t^a = 1/(a+1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl ha),
    Real.one_rpow,Real.zero_rpow (by linarith : a+1 ≠ 0),sub_zero]

theorem profile_integral {a b A B : ℝ} (ha : -1 < a) (hb : -1 < b) {z : ℂ}
    (hz : z.re ≤ 3/2) (hf : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖vIntegrand z t‖ ≤ A*t^a + B*t^b) :
    ‖J z‖ ≤ A/(a+1) + B/(b+1) + topMass := by
  have hi (c : ℝ) (hc : -1 < c) : IntegrableOn (fun t : ℝ => t^c) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hc).1
  have hA := (hi a ha).const_mul A
  have hB := (hi b hb).const_mul B
  have hk := integrableOn_Ioi_rpow_of_lt (show -(3/2:ℝ) < -1 by norm_num) zero_lt_one
  have hs : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  have ht : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hm : AEStronglyMeasurable (vIntegrand z) (volume.restrict (Ioi 0)) :=
    (vIntegrand_cont z).aestronglyMeasurable measurableSet_Ioi
  have hx : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ‖vIntegrand z t‖ ≤ A*t^a + B*t^b := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t h
    exact hf t h.1 h.2
  have hy : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), ‖vIntegrand z t‖ ≤ t^(-(3/2:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t h
    exact vIntegrand_tail hz h
  have hi0 : IntegrableOn (vIntegrand z) (Ioc 0 1) :=
    (hA.add hB).mono' (hm.mono_set hs) hx
  have hi1 : IntegrableOn (vIntegrand z) (Ioi 1) := hk.mono' (hm.mono_set ht) hy
  have he : J z = ∫ t in Ioi 0, vIntegrand z t := by
    simp only [J,mellin,vIntegrand,smul_eq_mul]
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'
  rw [he,← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union hdis measurableSet_Ioi hi0 hi1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_le_of_norm_le hk hy))
  refine (norm_integral_le_of_norm_le (hA.add hB) hx).trans ?_
  change (∫ t in Ioc (0:ℝ) 1, A*t^a + B*t^b) ≤ _
  rw [integral_add hA hB,integral_const_mul,integral_const_mul,profile_mass ha,profile_mass hb]
  exact le_of_eq (by ring)

theorem profile_J {a b e C : ℝ} (hab : a < b) (hC : 1 ≤ C)
    (hv : ∀ t : ℝ, 0 < t → |V t| ≤ e*t^a + C*t^b) {z : ℂ}
    (hz : 1-a < z.re) (hz' : z.re ≤ 3/2) :
    ‖J z‖ ≤ e/(z.re-(1-a)) + C/(b-a) + topMass := by
  have hh (t : ℝ) (ht : 0 < t) (_ : t ≤ 1) :
      ‖vIntegrand z t‖ ≤ e*t^(z.re-2+a) + C*t^(z.re-2+b) := by
    rw [vIntegrand_norm z ht,Real.rpow_add ht,Real.rpow_add ht]
    exact (mul_le_mul_of_nonneg_left (hv t ht) (by positivity :
      0 ≤ t^(z.re-2))).trans (le_of_eq (by ring))
  refine (profile_integral (by linarith : -1 < z.re-2+a)
    (by linarith : -1 < z.re-2+b) hz' hh).trans ?_
  rw [show z.re-2+a+1=z.re-(1-a) by ring]
  have hC' : 0 ≤ C := by linarith
  gcongr
  linarith

#print axioms profile_integral
#print axioms profile_J
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set Filter
open scoped Topology

theorem boundary_witness {a : ℝ} (ha : 0 < a) (ha' : a < 1/2)
    {s : ℂ} (hs : s.re = 1-a) (hz : riemannZeta s = 0)
    (hv : VEstimate a) :
    ∃ m : ℝ, 0 < m ∧ ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d →
      m ≤ x*‖J (s+x)‖ := by
  have hr : 1/2 < s.re := by linarith
  have hpos : 0 < s.re := by linarith
  have hn : s ≠ 1 := by rintro rfl; norm_num at hs;linarith
  have hz' : regularZeta s = 0 := by
    rw [regularZeta_eq (ne_zero_of_re_pos hpos) hn,hz,mul_zero]
  let f := dslope regularZeta s
  have hd : ContinuousAt f s := continuousAt_dslope_same.mpr
    (regularZeta_diff (ne_zero_of_re_pos hpos))
  have hsig : 0 < ‖blockSignal s‖ := norm_pos_iff.mpr
    (mul_ne_zero (Gamma_ne_zero_of_re_pos hpos)
      (riemannZeta_ne_zero_of_one_le_re (by rw [two_mul,add_re];linarith)))
  let M := ‖f s‖+1
  have hM : 0 < M := by unfold M; positivity
  have hg : ∀ᶠ z : ℂ in 𝓝 s, ‖f z‖ < M :=
    hd.norm.eventually (gt_mem_nhds (by unfold M; linarith))
  have hp : ∀ᶠ z : ℂ in 𝓝 s, ‖blockSignal s‖/2 < ‖blockSignal z‖ :=
    (blockSignal_diff hr).continuousAt.norm.eventually (lt_mem_nhds (by linarith))
  obtain ⟨d,h0,hd⟩ := Metric.eventually_nhds_iff.mp (hg.and hp)
  refine ⟨(‖blockSignal s‖/2)/M,by positivity,min d (1/2),by positivity,?_⟩
  intro x hx hxd
  let z : ℂ := s+x
  have hz0 : z-s = x := by unfold z;ring
  have hre : z.re = 1-a+x := by rw [show z=s+x by rfl,add_re,ofReal_re,hs]
  have hd' : dist z s < d := by
    rw [dist_eq_norm,hz0,norm_real,Real.norm_of_nonneg hx.le]
    exact (lt_min_iff.mp hxd).1
  obtain ⟨hf,hb⟩ := hd hd'
  have hprod : regularZeta z * J z = blockSignal z :=
    band_product (by linarith : 1/2 ≤ 1-a) (by linarith) J (J_diff hv) J_product
      (s := z) ⟨show 1-a < z.re by linarith,show z.re < 2 by
        linarith [(lt_min_iff.mp hxd).2]⟩
  have he : (z-s)*f z = regularZeta z := by
    simpa only [smul_eq_mul,hz',sub_zero] using sub_smul_dslope regularZeta s z
  change (‖blockSignal s‖/2)/M ≤ x*‖J z‖
  rw [div_le_iff₀ hM]
  refine hb.le.trans ?_
  rw [← hprod,← he,hz0,norm_mul,norm_mul,norm_real,Real.norm_of_nonneg hx.le,
    mul_right_comm x]
  exact mul_le_mul_of_nonneg_left hf.le (by positivity)

theorem closed_boundary {a : ℝ} (ha : 0 < a) (ha' : a < 1/2)
    (hsmall : ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d →
      F t ≤ c * t^(a-1)) {s : ℂ} (hs : s.re = 1-a) :
    riemannZeta s ≠ 0 := by
  intro hz
  obtain ⟨b,hab,hb⟩ := exists_between ha'
  obtain ⟨D,hD,hv⟩ := profile_two_powers ha hab hb hsmall zero_lt_one
  have hV : VEstimate a := by
    refine ⟨1+D,?_⟩
    intro t ht
    by_cases h : t ≤ 1
    · have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht h hab.le)
        (by linarith : 0 ≤ D)
      linarith [hv t ht]
    have hp := le_of_not_ge h
    refine (V_envelope ht).trans ?_
    exact ((div_le_one ht).mpr hp).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hp ha.le))
  obtain ⟨m,hm,d,hd,hw⟩ := boundary_witness ha ha' hs hz hV
  obtain ⟨C,hC,hb'⟩ := profile_two_powers ha hab hb hsmall (show 0 < m/2 by positivity)
  let R := |C/(b-a)+topMass| + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨x,hx,hx'⟩ := exists_between (show 0 < min d (min (1/2) (m/2/R)) by positivity)
  obtain ⟨hx1,hx2⟩ := lt_min_iff.mp hx'
  obtain ⟨hx3,hx4⟩ := lt_min_iff.mp hx2
  have hre : (s+x).re = 1-a+x := by rw [add_re,ofReal_re,hs]
  have hj := profile_J hab hC hb'
    (show 1-a < (s+x).re by linarith) (by linarith)
  rw [hre,add_sub_cancel_left,add_assoc] at hj
  have hq : C/(b-a)+topMass ≤ R := by unfold R;linarith [le_abs_self (C/(b-a)+topMass)]
  have hu := (hw x hx hx1).trans (mul_le_mul_of_nonneg_left
    (hj.trans (add_le_add (le_refl _) hq)) hx.le)
  rw [mul_add,mul_div_cancel₀ _ hx.ne'] at hu
  rw [lt_div_iff₀ hR] at hx4
  linarith

theorem grid_closed {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : GridOften m L)
    {s : ℂ} (hs : nu m ≤ s.re) : riemannZeta s ≠ 0 := by
  rcases hs.eq_or_lt with he|ht
  · refine closed_boundary (alpha_range hm).1 (alpha_range hm).2 ?_ he.symm
    intro c hc
    rw [show alpha m-1 = -nu m by unfold nu;ring]
    exact grid_small hm hL hw hc
  exact grid_right hm hL hw s ht

theorem short_closed {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L) (hw : ShortOften m L)
    {s : ℂ} (hs : nu m ≤ s.re) : riemannZeta s ≠ 0 :=
  grid_closed hm hL (hw.grid hL) hs

#check grid_closed
#check short_closed
#print axioms grid_closed

#print axioms boundary_witness
#print axioms closed_boundary
#print axioms short_closed
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter DyadicCheck

theorem W_fixed_closed {m H : ℕ} (hm : 2 ≤ m) (hw : ∀ h ≥ H, WAt m h)
    {s : ℂ} (hs : nu m ≤ s.re) : riemannZeta s ≠ 0 := by
  refine short_closed hm (show 1 ≤ 1 from le_rfl) ?_ hs
  refine eventually_atTop.2 ⟨H,fun k hk => ⟨k,le_rfl,by omega,fun j hj hj' => ?_⟩⟩
  rw [Nat.div_one] at hj'
  exact (WAt_iff hm).mp (hw k hk) j hj (by omega)

theorem short_violations {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L)
    {s : ℂ} (hs : nu m ≤ s.re) (hz : riemannZeta s = 0) (M : ℕ) :
    ∃ k ≥ M, ∀ h ≥ k, h ≤ k+L →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ h/L ∧
        ((2:ℝ)^h)^(-alpha m) * (B h (j*2^h) : ℝ) < (D h (j*2^h) : ℝ) := by
  by_contra! ht
  refine short_closed hm hL ?_ hs hz
  refine eventually_atTop.2 ⟨M,fun k hk => ?_⟩
  obtain ⟨h,hh,hl,hh'⟩ := ht k hk
  refine ⟨h,hh,hl,fun j hj hj' => ?_⟩
  have h1 : 0 < j*2^h := Nat.mul_pos hj (by positivity)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
  have hb := hh' j hj hj'
  rw [hi,D_cast,B_cast] at hb
  rw [hi,Nat.succ_sub_one]
  exact hb

#check W_fixed_closed
#check short_violations

#print axioms W_fixed_closed
#print axioms short_violations
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

def oscPair (A : ℕ → ℕ → ℂ) (N j k : ℕ) :=
  ∑ n ∈ range (2*N), A j n * conj (A k n)

theorem oscPair_swap (A : ℕ → ℕ → ℂ) (N j k : ℕ) :
    ‖oscPair A N j k‖ = ‖oscPair A N k j‖ := by
  rw [← Complex.norm_conj (oscPair A N j k)]
  unfold oscPair
  simp only [map_sum,map_mul,starRingEnd_self_apply]
  simp only [mul_comm]

theorem osc_energy (A : ℕ → ℕ → ℂ) (N H : ℕ) :
    ∑ n ∈ range (2*N), ‖∑ j ∈ range H, A j n‖^2 =
      ∑ j ∈ range H, ∑ k ∈ range H, (oscPair A N j k).re := by
  have he (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [he,map_sum,sum_mul]
  simp only [mul_sum,oscPair,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem osc_cauchy {N H : ℕ} (A : ℕ → ℕ → ℂ) {S : ℂ}
    (same : ∀ j < H, (∑ n ∈ range (2*N), A j n) = S) :
    (H:ℝ)^2 * ‖S‖^2 ≤ (2*(N:ℝ)) *
      ∑ j ∈ range H, ∑ k ∈ range H, (oscPair A N j k).re := by
  let f (n : ℕ) := ∑ j ∈ range H, A j n
  have he : ∑ n ∈ range (2*N), f n = (H:ℂ)*S := by
    unfold f
    rw [sum_comm,sum_congr rfl (g := fun _ => S) (fun j hj => same j (mem_range.mp hj))]
    simp
  have hh := norm_sum_le (range (2*N)) f
  rw [he,norm_mul,Complex.norm_natCast] at hh
  rw [← osc_energy, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul,
    Nat.cast_ofNat] using sum_mul_sq_le_sq_mul_sq (range (2*N)) (fun _ => (1:ℝ)) (fun n => ‖f n‖)

theorem osc_average {N H : ℕ} (A : ℕ → ℕ → ℂ) {S : ℂ} {M : ℝ} (hm : 0 ≤ M)
    (same : ∀ j < H, ∑ n ∈ range (2*N), A j n = S)
    (diag : ∀ j < H, ‖oscPair A N j j‖ ≤ N)
    (off : ∀ j < H, ∀ k < H, j < k → ‖oscPair A N j k‖ ≤ M) :
    (H:ℝ)^2 * ‖S‖^2 ≤ 2*(N:ℝ) * (H * ((N:ℝ)+H*M)) := by
  refine (osc_cauchy A same).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 (j : ℕ) (hj : j ∈ range H) :
      ∑ k ∈ range H, (oscPair A N j k).re ≤ (N:ℝ)+H*M := by
    calc
      _ ≤ ∑ k ∈ range H, ((if j=k then (N:ℝ) else 0) + M) := by
        refine sum_le_sum fun k hk => (Complex.re_le_norm _).trans ?_
        have hj' := mem_range.mp hj
        have hk' := mem_range.mp hk
        by_cases he : j=k
        · subst k
          rw [if_pos rfl]
          exact (diag j hj').trans (le_add_of_nonneg_right hm)
        rw [if_neg he,zero_add]
        rcases (by omega : j < k ∨ k < j) with ht|ht
        · exact off _ hj' _ hk' ht
        rw [oscPair_swap]
        exact off _ hk' _ hj' ht
      _ = _ := by simp [sum_add_distrib,hj]
  refine (sum_le_sum h1).trans ?_
  simp only [sum_const,card_range,nsmul_eq_mul,le_refl]

#print axioms osc_average
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

def oscExp (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def oscSum (f : ℝ → ℝ) (a b : ℕ) := ∑ n ∈ Ico a b, oscExp (f n)
def oscDiff (f : ℝ → ℝ) (d : ℕ) := fun x => f x - f (x+d)
def oscMask (f : ℝ → ℝ) (a b n : ℕ) :=
  if n ∈ Ico a b then oscExp (f n) else 0
def oscArray (f : ℝ → ℝ) (a b D j n : ℕ) := oscMask f a b (n+j*D)

theorem osc_norm (x : ℝ) : ‖oscExp x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem osc_diff_eq (x y : ℝ) : oscExp x * conj (oscExp y) = oscExp (x-y) := by
  rw [oscExp,oscExp,oscExp,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem osc_mask_sum {N a b m : ℕ} (hm : m ≤ a) (hb : b ≤ 2*N)
    (v : ℕ → ℂ) (hv : ∀ n, n ∉ Ico a b → v n=0) :
    ∑ n ∈ range (2*N), v (n+m) = ∑ n ∈ Ico a b, v n := by
  rw [range_eq_Ico,sum_Ico_add']
  refine (sum_subset ?_ (fun n _ hn => hv n hn)).symm
  intro n hn
  rw [mem_Ico] at hn ⊢
  omega

theorem osc_same {N a b D H : ℕ} (ha : N ≤ a) (hb : b ≤ 2*N) (hd : H*D ≤ N)
    (f : ℝ → ℝ) (j : ℕ) (hj : j < H) :
    ∑ n ∈ range (2*N), oscArray f a b D j n = oscSum f a b := by
  have h1 := (Nat.mul_le_mul_right D hj.le).trans (hd.trans ha)
  unfold oscArray
  rw [osc_mask_sum h1 hb (oscMask f a b) (fun n hn => if_neg hn)]
  exact sum_congr rfl fun n hn => if_pos hn

theorem osc_pair_eq {N a b D H : ℕ} (ha : N ≤ a) (hb : b ≤ 2*N) (hd : H*D ≤ N)
    (f : ℝ → ℝ) (j k : ℕ) (hj : j < H) (hk : j ≤ k) :
    oscPair (oscArray f a b D) N j k =
      oscSum (oscDiff f ((k-j)*D)) a (b-(k-j)*D) := by
  let d := (k-j)*D
  have h1 := (Nat.mul_le_mul_right D hj.le).trans (hd.trans ha)
  have h2 : b-d ≤ 2*N := (Nat.sub_le _ _).trans hb
  let v := fun n => oscMask f a b n * conj (oscMask f a b (n+d))
  have hv (n : ℕ) (hn : n ∉ Ico a (b-d)) : v n = 0 := by
    by_cases h : n ∈ Ico a b
    · have h' : n+d ∉ Ico a b := by simp only [mem_Ico] at h hn ⊢; omega
      simp only [v,oscMask,if_neg h',map_zero,mul_zero]
    simp only [v,oscMask,if_neg h,zero_mul]
  have he : k*D=j*D+d := by
    unfold d
    rw [← Nat.add_mul,Nat.add_sub_of_le hk]
  unfold oscPair oscArray
  simp only [he,← Nat.add_assoc]
  change (∑ n ∈ range (2*N), v (n+j*D)) = _
  rw [osc_mask_sum h1 h2 v hv]
  unfold oscSum
  refine sum_congr rfl fun n hn => ?_
  have hh : n ∈ Ico a b := by simp only [mem_Ico] at hn ⊢;omega
  have hh' : n+d ∈ Ico a b := by simp only [mem_Ico] at hn ⊢;omega
  change v n = oscExp (oscDiff f d n)
  simp only [v,oscMask,if_pos hh,if_pos hh',osc_diff_eq,oscDiff,Nat.cast_add]

theorem osc_diag {N a b D H : ℕ} (ha : N ≤ a) (hb : b ≤ 2*N) (hd : H*D ≤ N)
    (f : ℝ → ℝ) (j : ℕ) (hj : j < H) : ‖oscPair (oscArray f a b D) N j j‖ ≤ N := by
  rw [osc_pair_eq ha hb hd f j j hj le_rfl,oscSum]
  refine (norm_sum_le _ _).trans ?_
  simp only [osc_norm,sum_const, nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast (by omega : b-(j-j)*D-a ≤ N)

#print axioms osc_pair_eq
#print axioms osc_diag
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

theorem osc_step {N H : ℕ} {S y : ℝ} (hN : 0 < N) (hy : 0 < y)
    (hH : 8*y^2 ≤ (H:ℝ)) (hS : 0 ≤ S)
    (h : (H:ℝ)^2*S^2 ≤ 2*(N:ℝ) * (H*((N:ℝ)+H*(N/(8*y^2)))) ) :
    S ≤ (N:ℝ) / y := by
  have hp : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : (N:ℝ) ≤ (H:ℝ)*(N/(8*y^2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hH hn.le).trans_eq (mul_comm _ _)
  have h2 : (H:ℝ)^2*S^2 ≤ (H:ℝ)^2 * ((N:ℝ)/y)^2 := by
    refine h.trans ?_
    calc
      _ ≤ 2*(N:ℝ) * (H*(H*(N/(8*y^2))+H*(N/(8*y^2)))) := by gcongr
      _ = (H:ℝ)^2 * ((N:ℝ)/y)^2 / 2 := by field_simp;norm_num
      _ ≤ _ := half_le_self (by positivity)
  exact (pow_le_pow_iff_left₀ hS (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    (le_of_mul_le_mul_left h2 (by positivity))

theorem osc_reduce {N a b D H : ℕ} {y : ℝ} (hN : 0 < N)
    (ha : N ≤ a) (hb : b ≤ 2*N) (hd : H*D ≤ N) (hy : 0 < y) (hH : 8*y^2 ≤ (H:ℝ))
    (f : ℝ → ℝ)
    (off : ∀ j : ℕ, 1 ≤ j → j ≤ H →
      ‖oscSum (oscDiff f (j*D)) a (b-j*D)‖ ≤ (N:ℝ)/(8*y^2)) :
    ‖oscSum f a b‖ ≤ (N:ℝ)/y := by
  refine osc_step hN hy hH (norm_nonneg _) (osc_average _ (by positivity)
    (osc_same ha hb hd f) (osc_diag ha hb hd f) ?_)
  intro j hj k hk hjk
  rw [osc_pair_eq ha hb hd f j k hj hjk.le]
  exact off _ (by omega) (by omega)

theorem osc_unit {x u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ‖oscExp (x+u) - oscExp x - u * (oscExp x * Complex.I)‖ ≤ u^2 := by
  have hn : ‖(u:ℂ)*Complex.I‖ = u := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  have he := Complex.norm_exp_sub_one_sub_id_le (hn.le.trans hu')
  rw [hn] at he
  have h : oscExp (x+u) - oscExp x - u * (oscExp x * Complex.I) =
      oscExp x * (Complex.exp ((u:ℂ)*Complex.I)-1-(u:ℂ)*Complex.I) := by
    rw [oscExp,Complex.ofReal_add,add_mul,Complex.exp_add,oscExp]
    ring
  rw [h,norm_mul,osc_norm,one_mul]
  exact he

#print axioms osc_reduce
#print axioms osc_unit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

def oscInc (f : ℝ → ℝ) (n : ℕ) := f ((n+1:ℕ):ℝ) - f (n:ℝ)

theorem osc_err {f : ℝ → ℝ} {n : ℕ} (hu : 0 < oscInc f n)
    (hu' : oscInc f n ≤ 1) :
    ‖oscExp (f n)*Complex.I -
        (oscExp (f ((n+1:ℕ):ℝ))-oscExp (f n)) * (((oscInc f n)⁻¹:ℝ):ℂ)‖ ≤ oscInc f n := by
  let u := oscInc f n
  have he : f n + u = f ((n+1:ℕ):ℝ) := by unfold u oscInc;ring
  have hh := osc_unit (x := f n) hu.le hu'
  change ‖oscExp (f n+u) - _ - _‖ ≤ _ at hh
  rw [he] at hh
  have hp : 0 < u := hu
  have hn : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hid : oscExp (f n)*Complex.I -
      (oscExp (f ((n+1:ℕ):ℝ))-oscExp (f n)) * ((u⁻¹:ℝ):ℂ) =
      -((oscExp (f ((n+1:ℕ):ℝ))-oscExp (f n) - u*(oscExp (f n)*Complex.I)) * ((u⁻¹:ℝ):ℂ)) := by
    rw [Complex.ofReal_inv]
    field_simp
    ring
  rw [hid,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_right hh (inv_pos.mpr hp).le).trans_eq (by
    change u^2 * u⁻¹ = u
    field_simp)

theorem osc_first_aux (f : ℝ → ℝ) (a b : ℕ) (hab : a ≤ b)
    {V U : ℝ} (hV : 0 ≤ V) (hU : U ≤ 1)
    (hp : ∀ n ∈ Ico a b, 0 < oscInc f n ∧ oscInc f n ≤ U ∧ (oscInc f n)⁻¹ ≤ V)
    (hd : ∀ n ∈ Ico a b, ∀ m ∈ Ico a b, n ≤ m → oscInc f m ≤ oscInc f n) :
    ‖oscSum f a b * Complex.I - oscExp (f b)*V‖ ≤ V + ((b:ℝ)-a)*U := by
  induction b,hab using Nat.le_induction generalizing V with
  | base => simp [oscSum,osc_norm,abs_of_nonneg hV]
  | succ b hab ih =>
    obtain ⟨ht,ht',hvt⟩ := hp b (mem_Ico.mpr ⟨hab,by omega⟩)
    let v := (oscInc f b)⁻¹
    have hv : 0 < v := inv_pos.mpr ht
    have hv' : v ≤ V := hvt
    have inc (n : ℕ) (hn : n ∈ Ico a b) : n ∈ Ico a (b+1) := by
      simp only [mem_Ico] at hn ⊢;omega
    have hprev := ih hv.le (fun n hn => ⟨(hp n (inc n hn)).1,(hp n (inc n hn)).2.1,
      (inv_anti₀ ht (hd n (inc n hn) b (mem_Ico.mpr ⟨hab,by omega⟩) (mem_Ico.mp hn).2.le))⟩)
      (fun n hn m hm => hd n (inc n hn) m (inc m hm))
    have hrem : ‖oscExp (f ((b+1:ℕ):ℝ)) * ((v:ℂ)-(V:ℂ))‖ = V-v := by
      rw [norm_mul,osc_norm,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hv'),neg_sub]
    have herr := (osc_err ht (ht'.trans hU)).trans ht'
    have he : oscSum f a (b+1) * Complex.I - oscExp (f ((b+1:ℕ):ℝ))*V =
        (oscSum f a b * Complex.I - oscExp (f b)*v) +
        (oscExp (f b)*Complex.I - (oscExp (f ((b+1:ℕ):ℝ))-oscExp (f b))*v) +
        oscExp (f ((b+1:ℕ):ℝ))*((v:ℂ)-(V:ℂ)) := by
      rw [oscSum,sum_Ico_succ_top hab,oscSum];ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hprev herr)) hrem.le).trans ?_)
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem osc_first (f : ℝ → ℝ) (a b : ℕ) (hab : a ≤ b)
    {V U : ℝ} (hV : 0 ≤ V) (hU : U ≤ 1)
    (hp : ∀ n ∈ Ico a b, 0 < oscInc f n ∧ oscInc f n ≤ U ∧ (oscInc f n)⁻¹ ≤ V)
    (hd : ∀ n ∈ Ico a b, ∀ m ∈ Ico a b, n ≤ m → oscInc f m ≤ oscInc f n) :
    ‖oscSum f a b‖ ≤ 2*V + ((b:ℝ)-a)*U := by
  have he := osc_first_aux f a b hab hV hU hp hd
  have hh := norm_sub_norm_le (oscSum f a b * Complex.I) (oscExp (f b)*V)
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,osc_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hV] at hh
  linarith

#print axioms osc_err
#print axioms osc_first
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

structure OscProfile (N a b k : ℕ) (T C : ℝ) (f : ℝ → ℝ)
    (p : ℕ → ℝ → ℝ) : Prop where
  first : ∀ x : ℝ, 0 < x → HasDerivAt f (p 0 x) x
  step : ∀ j : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (p j) (-p (j+1) x) x
  size : ∀ j : ℕ, j ≤ k+1 → ∀ x : ℝ, a ≤ x → x ≤ b →
    T ≤ C*(N:ℝ)^(j+1)*p j x ∧ (N:ℝ)^(j+1)*p j x ≤ C*T

theorem osc_mvt {g p : ℝ → ℝ} (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (p x) x)
    {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    ∃ y : ℝ, x < y ∧ y < x+d ∧ g (x+d)-g x = p y*d := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope g p (by linarith : x < x+d)
    (fun u hu => (hg u (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hg u (hx.trans hu.1))
  rw [add_sub_cancel_left,eq_div_iff hd.ne'] at he
  exact ⟨y,hy.1,hy.2,he.symm⟩

theorem OscProfile.delta {N a b k : ℕ} {T C : ℝ} {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    (h : OscProfile N a b (k+1) T C f p) (hN : 0 < N) (ha : N ≤ a)
    {d : ℕ} (hd : 0 < d) :
    OscProfile N a (b-d) k (T*d/N) C (oscDiff f d) (fun j => oscDiff (p j) d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (h.first x hx).sub (by simpa [Function.comp_def] using
      (h.first (x+d) (by positivity)).comp x ((hasDerivAt_id' x).add_const (d:ℝ)))
  · intro j x hx
    have he : -oscDiff (p (j+1)) d x = -p (j+1) x - -p (j+1) (x+d) := by
      unfold oscDiff;ring
    rw [he]
    exact (h.step j x hx).sub (by simpa [Function.comp_def] using
      (h.step j (x+d) (by positivity)).comp x ((hasDerivAt_id' x).add_const (d:ℝ)))
  · intro j hj x hx hx'
    have hx0 := hN'.trans_le ((Nat.cast_le.mpr ha).trans hx)
    have hdb : d ≤ b := by
      by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn.le,Nat.cast_zero] at hx'
      linarith
    rw [Nat.cast_sub hdb] at hx'
    obtain ⟨y,hy,hy',he⟩ := osc_mvt (g := p j) (p := fun t => -p (j+1) t)
      (h.step j) hx0 hd'
    obtain ⟨h1,h2⟩ := h.size (j+1) (by omega) y (by linarith) (by linarith)
    have ht : oscDiff (p j) d x = p (j+1) y * d := by unfold oscDiff;linarith
    rw [ht,div_le_iff₀ hN',← mul_div_assoc,le_div_iff₀ hN']
    rw [pow_succ (N:ℝ) (j+1)] at h1 h2
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h1 hd'.le]
    · linarith only [mul_le_mul_of_nonneg_right h2 hd'.le]

theorem OscProfile.lower {N a b k : ℕ} {T C : ℝ} {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    (h : OscProfile N a b k T C f p) (hN : 0 < N) (hT : 0 < T) (hC : 0 < C)
    {j : ℕ} (hj : j ≤ k+1) {x : ℝ} (hx : a ≤ x) (hx' : x ≤ b) :
    0 < p j x := by
  exact pos_of_mul_pos_right (hT.trans_le (h.size j hj x hx hx').1) (by positivity)

#print axioms OscProfile.delta
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

theorem OscProfile.sample {N a b k : ℕ} {T C : ℝ} {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    (h : OscProfile N a b k T C f p) (hN : 0 < N) (ha : N ≤ a)
    {n : ℕ} (hn : n ∈ Ico a b) : ∃ x : ℝ, n < x ∧ x < n+1 ∧
    a ≤ x ∧ x ≤ b ∧ oscInc f n = p 0 x := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hn
  have hx : 0 < (n:ℝ) := by exact_mod_cast (hN.trans_le (ha.trans hl))
  obtain ⟨x,hx1,hx2,he⟩ := osc_mvt h.first hx zero_lt_one
  refine ⟨x,hx1,hx2,(Nat.cast_le.mpr hl).trans hx1.le,hx2.le.trans ?_,?_⟩
  · exact_mod_cast (show n+1 ≤ b from hr)
  · simpa only [oscInc,Nat.cast_succ,mul_one] using he

theorem OscProfile.slope {N a b k : ℕ} {T C : ℝ} {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    (h : OscProfile N a b k T C f p) (hN : 0 < N) (ha : N ≤ a)
    (hT : 0 < T) (hC : 0 < C) :
    ∀ n ∈ Ico a b, 0 < oscInc f n ∧ oscInc f n ≤ C*T/N ∧
      (oscInc f n)⁻¹ ≤ C*N/T := by
  intro n hn
  obtain ⟨x,_,_,hl,hr,he⟩ := h.sample hN ha hn
  have hp := h.lower hN hT hC (show 0 ≤ k+1 by omega) hl hr
  obtain ⟨hu,hv⟩ := h.size 0 (by omega) x hl hr
  norm_num at hu hv
  rw [he]
  refine ⟨hp,(le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr (by linarith),?_⟩
  rw [inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,le_div_iff₀ hT]
  linarith

theorem OscProfile.anti {N a b k : ℕ} {T C : ℝ} {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    (h : OscProfile N a b k T C f p) (hN : 0 < N) (ha : N ≤ a) (hT : 0 < T)
    (hC : 0 < C) :
    ∀ n ∈ Ico a b, ∀ m ∈ Ico a b, n ≤ m → oscInc f m ≤ oscInc f n := by
  intro n hn m hm hnm
  rcases hnm.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨x,hx,hx',hl,_,h1⟩ := h.sample hN ha hn
  obtain ⟨y,hy,_,_,hr,h2⟩ := h.sample hN ha hm
  have hxy : x < y := hx'.trans ((by exact_mod_cast (show n+1 ≤ m from hlt) : (n:ℝ)+1 ≤ m).trans_lt hy)
  have hx0 : 0 < x := (Nat.cast_nonneg _).trans_lt hx
  obtain ⟨z,hz,hz',he⟩ := osc_mvt (g := p 0) (p := fun t => -p 1 t) (h.step 0)
    hx0 (sub_pos.mpr hxy)
  rw [show x+(y-x) = y by ring] at hz' he
  have hp := h.lower hN hT hC (show 1 ≤ k+1 by omega) (hl.trans hz.le) (hz'.le.trans hr)
  rw [h2,h1]
  exact sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hp.le) (sub_nonneg.mpr hxy.le)))

theorem OscProfile.short {N a b k : ℕ} {T C : ℝ} {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    (h : OscProfile N a b k T C f p) (hN : 0 < N) (ha : N ≤ a)
    (hb : b ≤ 2*N) (hab : a ≤ b) (hT : 0 < T) (hC : 0 < C) (hu : C*T ≤ N) :
    ‖oscSum f a b‖ ≤ 2*(C*N/T) + C*T := by
  have ht : C*T/N ≤ 1 := (div_le_one (by positivity)).mpr hu
  refine (osc_first f a b hab (by positivity) ht (h.slope hN ha hT hC)
    (h.anti hN ha hT hC)).trans (add_le_add (le_refl _) ?_)
  have h1 : (b:ℝ)-a ≤ N := by
    have h2 : (b:ℝ) ≤ 2*N := by exact_mod_cast hb
    linarith [Nat.cast_le (α := ℝ) |>.mpr ha]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C*T/N)).trans_eq
    (mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0))

#print axioms OscProfile.short
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

theorem osc_base {N : ℕ} {C x T y : ℝ} (hx : 4 ≤ x) (hN : x^16 = (N:ℝ))
    (hC : 0 < C) (hCx : C ≤ x) (hy : 0 < y) (hy' : y ≤ x)
    (hL : x^4 ≤ T) (hU : T ≤ x^8) :
    C*T ≤ N ∧ 2*(C*N/T) + C*T ≤ (N:ℝ)/y := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hL
  have h1 : C*T ≤ (N:ℝ) := by
    rw [← hN]
    calc
      _ ≤ x*x^8 := by gcongr
      _ = x^9 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by omega)
  refine ⟨h1,?_⟩
  have h2 : 4*C*y ≤ T := by
    calc
      _ ≤ x*x*x := by gcongr
      _ = x^3 := by ring
      _ ≤ x^4 := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ _ := hL
  have h3 : 2*C*T*y ≤ N := by
    rw [← hN]
    calc
      _ ≤ x*x*x^8*x := by gcongr;linarith
      _ = x^11 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by omega)
  have h4 : 2*(C*N/T) ≤ (N:ℝ)/y/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) N),h2]
  have h5 : C*T ≤ (N:ℝ)/y/2 := by field_simp;linarith
  linarith

theorem osc_grid {N : ℕ} {x : ℝ} (hx : 4 ≤ x) (hN : x^16 = (N:ℝ)) :
    ∃ H D : ℕ, x ≤ H ∧ H*D ≤ N ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ H → x^12 ≤ ((j*D:ℕ):ℝ) ∧ ((j*D:ℕ):ℝ) ≤ x^14 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let H := ⌈x⌉₊
  let D := ⌈x^12⌉₊
  have hh : x ≤ H := Nat.le_ceil _
  have hd : x^12 ≤ D := Nat.le_ceil _
  have hh' : (H:ℝ) ≤ 2*x := by unfold H;linarith [Nat.ceil_lt_add_one hx0.le]
  have hd' : (D:ℝ) ≤ 2*x^12 := by
    unfold D
    linarith [Nat.ceil_lt_add_one (pow_nonneg hx0.le 12),
      show 1 ≤ x^12 from one_le_pow₀ hx1]
  have hu : ((H*D:ℕ):ℝ) ≤ x^14 := by
    rw [Nat.cast_mul]
    calc
      _ ≤ 2*x*(2*x^12) := by gcongr
      _ = 4*x^13 := by ring
      _ ≤ x*x^13 := by gcongr
      _ = _ := by ring
  have hb : ((H*D:ℕ):ℝ) ≤ N :=
    hu.trans ((pow_le_pow_right₀ hx1 (show 14 ≤ 16 by omega)).trans_eq hN)
  refine ⟨H,D,hh,by exact_mod_cast hb,fun j hj hj' => ⟨hd.trans ?_,le_trans ?_ hu⟩⟩
  · exact_mod_cast (show D ≤ j*D by simpa using Nat.mul_le_mul_right D hj)
  · exact_mod_cast Nat.mul_le_mul_right D hj'

theorem osc_frequency {N k d : ℕ} {x T : ℝ} (hx : 4 ≤ x) (hN : x^16 = (N:ℝ))
    (hL : x^8 < T) (hU : T ≤ x^(8+(k+1))) (hl : x^12 ≤ d) (hu : (d:ℝ) ≤ x^14) :
    x^4 ≤ T*d/N ∧ T*d/N ≤ x^(8+k) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hT : 0 < T := lt_trans (by positivity) hL
  rw [← hN,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact (show x^4*x^16=x^8*x^12 by ring).le.trans (mul_le_mul hL.le hl
      (by positivity) hT.le)
  · refine (mul_le_mul hU hu (by positivity) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ hx1 (by omega)

#print axioms osc_base
#print axioms osc_grid
#print axioms osc_frequency
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

theorem osc_induct (k : ℕ) {N : ℕ} {C x : ℝ} (hx : 4 ≤ x) (hN : x^16 = (N:ℝ))
    (hC : 0 < C) (hCx : C ≤ x)
    {a b : ℕ} (ha : N ≤ a) (hb : b ≤ 2*N) {T y : ℝ}
    {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ} (h : OscProfile N a b k T C f p)
    (hy : 2 ≤ y) (hy' : y^(6^k) ≤ x) (hL : x^4 ≤ T) (hU : T ≤ x^(8+k)) :
    ‖oscSum f a b‖ ≤ (N:ℝ)/y := by
  have hx0 : 0 < x := by linarith
  have hNp : 0 < N := by
    have ht : (0:ℝ) < N := by rw [← hN]; positivity
    exact_mod_cast ht
  induction k generalizing a b T y f p with
  | zero =>
    by_cases he : a ≤ b
    · have hy0 : 0 < y := by linarith
      simp only [pow_zero,pow_one] at hy'
      obtain ⟨hc,hb'⟩ := osc_base hx hN hC hCx hy0 hy' hL hU
      exact (h.short hNp ha hb he (lt_of_lt_of_le (by positivity) hL) hC hc).trans hb'
    · have hy0 : 0 < y := by linarith
      rw [oscSum,Ico_eq_empty_of_le (le_of_not_ge he),sum_empty,norm_zero]
      positivity
  | succ k ih =>
    have hy0 : 0 < y := by linarith
    have hy1 : 1 ≤ y := by linarith
    have hyx : y ≤ x := by
      refine le_trans ?_ hy'
      simpa only [pow_one] using pow_le_pow_right₀ hy1
        (show 1 ≤ 6^(k+1) from one_le_pow₀ (by decide))
    by_cases he : T ≤ x^8
    · by_cases hab : a ≤ b
      · obtain ⟨hc,hb'⟩ := osc_base hx hN hC hCx hy0 hyx hL he
        exact (h.short hNp ha hb hab (lt_of_lt_of_le (by positivity) hL) hC hc).trans hb'
      · rw [oscSum,Ico_eq_empty_of_le (le_of_not_ge hab),sum_empty,norm_zero]
        positivity
    have hz : 2 ≤ 8*y^2 := by nlinarith
    have hz' : (8*y^2)^(6^k) ≤ x := by
      have ht : 8*y^2 ≤ y^6 := by
        have h4 := pow_le_pow_left₀ (by norm_num) hy 4
        nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg y)]
      refine (pow_le_pow_left₀ (by positivity) ht (6^k)).trans ?_
      rw [← pow_mul,← pow_succ']
      exact hy'
    have hz0 : 8*y^2 ≤ x := by
      refine le_trans ?_ hz'
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 8*y^2)
        (show 1 ≤ 6^k from one_le_pow₀ (by decide))
    obtain ⟨H,D,hH,hd,hg⟩ := osc_grid hx hN
    refine osc_reduce hNp ha hb hd hy0 (hz0.trans hH) f ?_
    intro j hj hj'
    obtain ⟨hl,hu⟩ := hg j hj hj'
    have hd' : 0 < j*D := Nat.cast_pos (α := ℝ) |>.mp
      (lt_of_lt_of_le (by positivity) hl)
    obtain ⟨ht,ht'⟩ := osc_frequency hx hN (lt_of_not_ge he) hU hl hu
    exact ih ha ((Nat.sub_le _ _).trans hb) (h.delta hNp ha hd') hz hz' ht ht'

#print axioms osc_induct
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

def logEnvelope (k : ℕ) : ℝ := 2^(k+2) + Nat.factorial (k+1) + 1

def logProfile (T : ℝ) (j : ℕ) (x : ℝ) := T*(Nat.factorial j:ℝ)/x^(j+1)

theorem log_profile_step (T : ℝ) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (logProfile T j) (-logProfile T (j+1) x) x := by
  have he : -logProfile T (j+1) x =
      (0*x^(j+1) - (T*(Nat.factorial j:ℝ))*(((j+1:ℕ):ℝ)*x^(j+1-1)))/(x^(j+1))^2 := by
    simp only [logProfile,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    field_simp
    ring
  rw [he]
  exact (hasDerivAt_const x (T*(Nat.factorial j:ℝ))).fun_div
    (hasDerivAt_pow (j+1) x) (pow_ne_zero _ hx.ne')

theorem log_profile {N a b : ℕ} {T : ℝ} (hN : 0 < N)
    (ha : N ≤ a) (hb : b ≤ 2*N) (hT : 0 < T) (k : ℕ) :
    OscProfile N a b k T (logEnvelope k) (fun x => T*Real.log x) (logProfile T) := by
  refine ⟨fun x hx => ?_,log_profile_step T,?_⟩
  · simpa [logProfile,div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul T
  intro j hj x hx hx'
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h1 : (N:ℝ) ≤ x := (Nat.cast_le.mpr ha).trans hx
  have h2 : x ≤ 2*N := hx'.trans (by exact_mod_cast hb)
  have hx0 := hn.trans_le h1
  have hc : 2^(j+1) ≤ logEnvelope k := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show j+1 ≤ k+2 by omega)).trans ?_
    unfold logEnvelope
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial (k+1))]
  have hc' : (Nat.factorial j:ℝ) ≤ logEnvelope k := by
    refine (Nat.cast_le.mpr (Nat.factorial_le hj)).trans ?_
    unfold logEnvelope
    linarith [show 0 ≤ (2:ℝ)^(k+2) by positivity]
  have hj1 : 1 ≤ (Nat.factorial j:ℝ) := by exact_mod_cast (show 1 ≤ Nat.factorial j from Nat.factorial_pos j)
  have hp : 0 < logEnvelope k := lt_of_lt_of_le (by norm_num) (hj1.trans hc')
  unfold logProfile
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ T*((2*N:ℝ)^(j+1)) := by gcongr
      _ = 2^(j+1)*(N:ℝ)^(j+1)*(T*1) := by rw [mul_pow];ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ x^(j+1)*(T*logEnvelope k) := by gcongr
      _ = _ := by ring

theorem osc_negate (f : ℝ → ℝ) (a b : ℕ) :
    ‖oscSum (fun x => -f x) a b‖ = ‖oscSum f a b‖ := by
  rw [← Complex.norm_conj (oscSum f a b)]
  unfold oscSum
  congr 1
  rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [oscExp,oscExp,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]

#print axioms log_profile
#print axioms osc_negate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter

theorem osc_log_abs {N a b k : ℕ} {T x y : ℝ}
    (hx : 4 ≤ x) (hN : x^16 = (N:ℝ)) (hNp : 0 < N)
    (hCx : logEnvelope k ≤ x) (ha : N ≤ a) (hb : b ≤ 2*N)
    (hy : 2 ≤ y) (hy' : y^(6^k) ≤ x) (hL : x^4 ≤ |T|) (hU : |T| ≤ x^(8+k)) :
    ‖oscSum (fun u => -T*Real.log u) a b‖ ≤ (N:ℝ)/y := by
  have hx0 : 0 < x := by linarith
  have hT : 0 < |T| := lt_of_lt_of_le (by positivity) hL
  have hc : 0 < logEnvelope k := by unfold logEnvelope;positivity
  have H := osc_induct k hx hN hc hCx ha hb (log_profile hNp ha hb hT k) hy hy' hL hU
  rcases le_total 0 T with ht|ht
  · rw [abs_of_nonneg ht] at H
    simpa only [neg_mul] using (osc_negate (fun u => T*Real.log u) a b).le.trans H
  · rw [abs_of_nonpos ht] at H
    exact H

def OscRange (K : ℕ) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ a b : ℕ, N ≤ a → b ≤ 2*N → ∀ t : ℝ, (N:ℝ) ≤ |t|^4 → |t| ≤ (N:ℝ)^K →
    ‖oscSum (fun u => -t*Real.log u) a b‖ ≤ (N:ℝ)^((1:ℝ)-2*δ)

def freqScale (K : ℕ) : ℝ := 32*6^(16*K)

theorem osc_power_at (K N : ℕ) (hn : 1 ≤ N)
    (h4 : 4 ≤ (N:ℝ)^(1/16:ℝ)) (hc : logEnvelope (16*K) ≤ (N:ℝ)^(1/16:ℝ))
    (h2 : 2 ≤ (N:ℝ)^(2*(1/freqScale K))) :
    OscRange K (1/freqScale K) N := by
  let k := 16*K
  let δ : ℝ := 1/(32*(6:ℝ)^k)
  change OscRange K δ N
  change 2 ≤ (N:ℝ)^(2*δ) at h2
  intro a b ha hb t ht hu
  let x := (N:ℝ) ^ (1/16:ℝ)
  let y := (N:ℝ) ^ (2*δ)
  have hNp : 0 < N := hn
  have hp : 0 < (N:ℝ) := by exact_mod_cast hNp
  have hx0 : 4 ≤ x := h4
  have hx1 : 1 ≤ x := by linarith
  have hN : x^16 = (N:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have he : y^(6^k) = x := by
    unfold y x
    rw [← Real.rpow_mul_natCast hp.le,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    unfold δ
    field_simp
    norm_num
  have hL : x^4 ≤ |t| := by
    apply (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg t) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact hN.le.trans ht
  have hU : |t| ≤ x^(8+k) := by
    rw [← hN,← pow_mul] at hu
    exact hu.trans (pow_le_pow_right₀ hx1 (by unfold k;omega))
  rw [Real.rpow_sub hp,Real.rpow_one]
  exact osc_log_abs hx0 hN hNp (show logEnvelope k ≤ x from hc) ha hb
    (show 2 ≤ y from h2) he.le hL hU

theorem osc_power (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/16 ∧ ∀ᶠ N : ℕ in atTop, OscRange K δ N := by
  let k := 16*K
  let δ : ℝ := 1/(32*(6:ℝ)^k)
  have hδ : 0 < δ := by unfold δ;positivity
  have hδ' : δ < 1/16 := by
    unfold δ
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [show 1 ≤ (6:ℝ)^k from one_le_pow₀ (by norm_num)]
  refine ⟨δ,hδ,hδ',?_⟩
  have hx := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hy := (tendsto_rpow_atTop (by positivity : (0:ℝ) < 2*δ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hx.eventually (eventually_ge_atTop 4),
    hx.eventually (eventually_ge_atTop (logEnvelope k)),
    hy.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with N h4 hc h2 hn
  exact osc_power_at K N hn h4 hc h2

#print axioms osc_log_abs
#print axioms osc_power
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

theorem sliding_weight_aux (z : ℕ → ℂ) (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) {U : ℝ}
    (hu : ∀ j ∈ Icc a b, ‖∑ n ∈ Ico a j, z n‖ ≤ U)
    (hw : ∀ j ∈ Ico a b, w (j+1) ≤ w j) :
    ‖(∑ n ∈ Ico a b, z n * w n) - (∑ n ∈ Ico a b, z n) * w b‖ ≤ U * (w a - w b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hd := hw b (mem_Ico.mpr ⟨hab,by omega⟩)
    have hs := hu (b+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have ht := ih (fun j hj => hu j (by simp only [mem_Icc] at hj ⊢;omega))
      (fun j hj => hw j (by simp only [mem_Ico] at hj ⊢;omega))
    have he : (∑ n ∈ Ico a (b+1), z n * w n) - (∑ n ∈ Ico a (b+1), z n) * w (b+1) =
        ((∑ n ∈ Ico a b, z n * w n) - (∑ n ∈ Ico a b, z n) * w b) +
        (∑ n ∈ Ico a (b+1), z n) * ((w b-w (b+1) : ℝ):ℂ) := by
      rw [sum_Ico_succ_top hab,sum_Ico_succ_top hab,Complex.ofReal_sub]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hd)]
    exact (add_le_add ht (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hd))).trans_eq (by ring)

theorem sliding_weight (z : ℕ → ℂ) (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) {U : ℝ}
    (hu : ∀ j ∈ Icc a b, ‖∑ n ∈ Ico a j, z n‖ ≤ U)
    (hw : ∀ j ∈ Ico a b, w (j+1) ≤ w j) (hb : 0 ≤ w b) :
    ‖∑ n ∈ Ico a b, z n * w n‖ ≤ U * w a := by
  have h := (norm_sub_norm_le _ _).trans (sliding_weight_aux z w a b hab hu hw)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb] at h
  linarith [mul_le_mul_of_nonneg_right (hu b (mem_Icc.mpr ⟨hab,le_rfl⟩)) hb]

theorem phase_split (s : ℂ) {n : ℕ} (hn : 0 < n) :
    (n:ℂ)^(-s) = oscExp (-s.im*Real.log n) * ((n:ℝ)^(-s.re):ℝ) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,Real.rpow_def_of_pos hx,oscExp,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  rw [show -s = -(s.re + s.im*Complex.I : ℂ) by rw [Complex.re_add_im]]
  ring

#print axioms sliding_weight
#print axioms phase_split
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

def zetaBlock (s : ℂ) (N : ℕ) := ∑ n ∈ Ico N (2*N), (n:ℂ)^(-s)

theorem phase_weight (s : ℂ) {N : ℕ} (hn : 1 ≤ N) (hs : 0 ≤ s.re)
    {U : ℝ} (hu : ∀ m ∈ Icc N (2*N), ‖oscSum (fun x => -s.im*Real.log x) N m‖ ≤ U) :
    ‖zetaBlock s N‖ ≤ U*(N:ℝ)^(-s.re) := by
  let z := fun n : ℕ => oscExp (-s.im*Real.log n)
  let w := fun n : ℕ => (n:ℝ)^(-s.re)
  have he : zetaBlock s N = ∑ n ∈ Ico N (2*N), z n * w n := by
    refine sum_congr rfl fun n h => phase_split _ ?_
    exact lt_of_lt_of_le hn (mem_Ico.mp h).1
  rw [he]
  refine sliding_weight z w N (2*N) (by omega) hu ?_ ?_
  · intro j hj
    have hj' : 0 < j := lt_of_lt_of_le hn (mem_Ico.mp hj).1
    exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (j:ℝ))
      (Nat.cast_le.mpr (Nat.le_succ j)) (neg_nonpos.mpr hs)
  · unfold w;positivity

theorem zetaBlock_basic (s : ℂ) {N : ℕ} (hn : 1 ≤ N) (hs : 0 ≤ s.re) :
    ‖zetaBlock s N‖ ≤ (N:ℝ)^(1-s.re) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]
  refine phase_weight s hn hs ?_
  intro m hm
  unfold oscSum
  refine (norm_sum_le _ _).trans ?_
  simp only [osc_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast (show m-N ≤ N by rw [mem_Icc] at hm;omega)

theorem zetaBlock_small (s : ℂ) {N K : ℕ} {δ : ℝ} (hn : 1 ≤ N)
    (hd : δ < 1/16) (hs : 1-δ ≤ s.re)
    (h : OscRange K δ N) (ht : (N:ℝ) ≤ |s.im|^4) (hu : |s.im| ≤ (N:ℝ)^K) :
    ‖zetaBlock s N‖ ≤ (N:ℝ)^(-δ) := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  refine (phase_weight s hn (by linarith)
    (fun _ hm => h N _ le_rfl (mem_Icc.mp hm).2 s.im ht hu)).trans ?_
  rw [← Real.rpow_add (by linarith : 0 < (N:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

#print axioms zetaBlock_basic
#print axioms zetaBlock_small
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set Filter MeasureTheory

def firstOnes (n : ℕ) : ℂ := if n=0 then 0 else 1

theorem sum_firstOnes (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, f k * firstOnes k = ∑ k ∈ Finset.Icc 1 m, f k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
    ← Finset.Icc_add_one_left_eq_Ioc, firstOnes, if_pos rfl, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [firstOnes, if_neg (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1;omega),mul_one]

theorem prefix_firstOnes (m : ℕ) : ∑ k ∈ Finset.Icc 0 m, firstOnes k = (m:ℂ) := by
  simpa [Nat.card_Icc] using sum_firstOnes (fun _ => 1) m

theorem abel_prefix {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (n:ℂ)^(-s) =
      (m:ℂ)^(-s)*m - ∫ x in Ioc (1:ℝ) m, deriv (fun y : ℝ => (y:ℂ)^(-s)) x * (⌊x⌋₊:ℂ) := by
  have hh : (-s).re < 0 := by rw [neg_re];linarith
  have hi := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one hh)
  have hd (t : ℝ) (ht : t ∈ Icc (1:ℝ) (m:ℝ)) :
      DifferentiableAt ℝ (fun y : ℝ => (y:ℂ)^(-s)) t :=
    (hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne'
      (neg_ne_zero.mpr (ne_zero_of_re_pos hs))).differentiableAt
  have h := sum_mul_eq_sub_integral_mul₀' firstOnes (by simp [firstOnes]) m hd
    (hi.mono_set Icc_subset_Ici_self)
  simp only [ofReal_natCast,prefix_firstOnes] at h
  rw [← sum_firstOnes (fun n => (n:ℂ)^(-s)) m]
  exact h

def fracTail (s : ℂ) (m : ℝ) :=
  ∫ x in Ioi m, fracWeight x * (x:ℂ)^(-(s+1))

theorem frac_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => fracWeight x * (x:ℂ)^(-(s+1))) (Ioi 1) := by
  have h : (-(s+1)).re < -1 := by rw [neg_re,add_re,one_re];linarith
  exact (integrableOn_Ioi_cpow_of_lt h zero_lt_one).bdd_mul fracWeight_meas.aestronglyMeasurable
    (Eventually.of_forall fracWeight_le)

theorem frac_split {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 1 ≤ m) :
    (∫ x in Ioc (1:ℝ) m, fracWeight x * (x:ℂ)^(-(s+1))) =
      fracMellin s - fracTail s m := by
  have hi := frac_integrable hs
  rw [fracMellin_eq,fracTail,intervalIntegral.integral_Ioi_sub_Ioi hi hm,
    intervalIntegral.integral_of_le hm]

#print axioms abel_prefix
#print axioms frac_split
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set Filter MeasureTheory

theorem cut_derivative {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 1 < x) :
    deriv (fun y : ℝ => (y:ℂ)^(-s)) x * (⌊x⌋₊:ℂ) =
      (-s)*((x:ℂ)^(-s) - fracWeight x * (x:ℂ)^(-(s+1))) := by
  have hp := zero_lt_one.trans hx
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : (x:ℂ)^(-s) = (x:ℂ)*(x:ℂ)^(-(s+1)) := by
    rw [show -s = 1 + -(s+1) by ring, cpow_add _ _ hn, cpow_one]
  rw [deriv_ofReal_cpow_const hp.ne' (neg_ne_zero.mpr <| ne_zero_of_re_pos hs),
    show -s-1 = -(s+1) by ring,he,fracWeight,indicator_of_mem (show x ∈ Ioi 1 from hx)]
  ring

theorem cut_integral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {m : ℝ} (hm : 1 ≤ m) :
    (∫ x in Ioc (1:ℝ) m, deriv (fun y : ℝ => (y:ℂ)^(-s)) x * (⌊x⌋₊:ℂ)) =
      (-s)*(((m:ℂ)^(-s)*m-1)/(1-s) - (fracMellin s - fracTail s m)) := by
  have hc : (0:ℝ) ∉ uIcc 1 m := by rw [uIcc_of_le hm];simp
  have hi : IntegrableOn (fun x : ℝ => (x:ℂ)^(-s)) (Ioc 1 m) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp
      (intervalIntegral.intervalIntegrable_cpow (Or.inr hc))
  have hj := (frac_integrable hs).mono_set (show Ioc 1 m ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  have h1 : -s ≠ -1 := fun h => hs1 (neg_injective h)
  have hm0 : (m:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le hm).ne'
  rw [setIntegral_congr_fun measurableSet_Ioc
    (fun x hx => cut_derivative hs (show 1 < x from hx.1)),integral_const_mul,
    integral_sub hi hj,frac_split hs hm,← intervalIntegral.integral_of_le hm,
    integral_cpow (Or.inr ⟨h1,hc⟩),ofReal_one,one_cpow,cpow_add _ _ hm0,cpow_one,
    show -s+1 = 1-s by ring]

theorem zeta_truncation {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 m, (n:ℂ)^(-s)) +
      (m:ℂ)^(-s)*m/(s-1) - s*fracTail s m := by
  have he := regularZeta_formula hs
  rw [regularZeta_eq (ne_zero_of_re_pos hs) hs1] at he
  have hn := sub_ne_zero.mpr hs1
  have hz : riemannZeta s = (s - s*(s-1)*fracMellin s)/(s-1) :=
    (eq_div_iff hn).mpr ((mul_comm _ _).trans he)
  rw [hz,abel_prefix hs m,cut_integral hs hs1 (by exact_mod_cast hm : 1 ≤ (m:ℝ)),
    ofReal_natCast,show 1-s = -(s-1) by ring]
  field_simp
  ring

#print axioms cut_integral
#print axioms zeta_truncation
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Set Filter MeasureTheory

theorem frac_tail_bound {s : ℂ} (hs : 1/2 ≤ s.re) {m : ℝ} (hm : 1 ≤ m) :
    ‖fracTail s m‖ ≤ 2/Real.sqrt m := by
  have hp := zero_lt_one.trans_le hm
  have hlt : (-3/2:ℝ) < -1 := by norm_num
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hlt hp) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := m))] with x hx
    have hx1 : m < x := hx
    have hx0 := hp.trans hx1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hp.trans hx1), neg_re, add_re, one_re]
    refine (mul_le_of_le_one_left (by positivity) (fracWeight_le x)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (hm.trans hx1.le) (by linarith)
  · rw [integral_Ioi_rpow_of_lt hlt hp,show (-3/2:ℝ)+1 = -(1/2) by norm_num,
      Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
    exact le_of_eq (by ring)

theorem cut_pole_bound {s : ℂ} {m : ℕ} (hs : 1/2 ≤ s.re) (ht : 1 ≤ |s.im|)
    (hm : 1 ≤ m) (hu : (m:ℝ) ≤ 2*|s.im|^2) :
    ‖(m:ℂ)^(-s)*m/(s-1)‖ ≤ 2 := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < ‖s-1‖ := lt_of_lt_of_le (zero_lt_one.trans_le ht)
    (by simpa using abs_im_le_norm (s-1))
  have hr : Real.sqrt m ≤ 2*|s.im| := by
    have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    nlinarith [Real.sqrt_nonneg m,abs_nonneg s.im]
  rw [norm_div,norm_mul,norm_natCast_cpow_of_pos (show 0 < m from hm), neg_re,norm_natCast,
    div_le_iff₀ hp]
  calc
    _ = (m:ℝ)^(1-s.re) := by
      rw [sub_eq_add_neg,Real.rpow_add (zero_lt_one.trans_le h1),Real.rpow_one,mul_comm]
    _ ≤ (m:ℝ)^((1:ℝ)/2) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow]
      exact hr.trans (mul_le_mul_of_nonneg_left (by simpa using abs_im_le_norm (s-1))
        (by norm_num))

theorem cut_tail_bound {s : ℂ} {m : ℕ} (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) (hm : 1 ≤ m) (hl : |s.im|^2 ≤ (m:ℝ)) :
    ‖s*fracTail s m‖ ≤ 6 := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hr : |s.im| ≤ Real.sqrt m :=
    (Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg _)).mpr hl
  have hn : ‖s‖ ≤ 3*Real.sqrt m := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
    linarith
  rw [norm_mul]
  exact (mul_le_mul hn (frac_tail_bound hs h1) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp;ring)

#print axioms frac_tail_bound
#print axioms cut_pole_bound
#print axioms cut_tail_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Complex

theorem dyadic_partial (s : ℂ) (J : ℕ) :
    (∑ n ∈ Ico (1:ℕ) (2^J), (n:ℂ)^(-s)) = ∑ j ∈ range J, zetaBlock s (2^j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,← ih,zetaBlock,pow_succ',sum_Ico_consecutive (fun n : ℕ => (n:ℂ)^(-s))
      (show 1 ≤ (2:ℕ)^J from one_le_pow₀ (by decide)) (show (2:ℕ)^J ≤ 2*2^J by omega)]

theorem dyadic_truncation {s : ℂ} (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) {J : ℕ} (hl : |s.im|^2 ≤ (2:ℝ)^J)
    (hu : (2:ℝ)^J ≤ 2*|s.im|^2) :
    ‖riemannZeta s‖ ≤ ‖∑ j ∈ range J, zetaBlock s (2^j)‖ + 9 := by
  let m : ℕ := 2^J
  have hm : 1 ≤ m := one_le_pow₀ (by decide)
  have hl' : |s.im|^2 ≤ (m:ℝ) := by unfold m;push_cast;exact hl
  have hu' : (m:ℝ) ≤ 2*|s.im|^2 := by unfold m;push_cast;exact hu
  have hne : s ≠ 1 := by rintro rfl;norm_num at ht
  have h1 : ‖(m:ℂ)^(-s)‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos (show 0 < m from hm),neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by linarith)
  have he : (∑ n ∈ Icc 1 m, (n:ℂ)^(-s)) =
      (∑ j ∈ range J, zetaBlock s (2^j)) + (m:ℂ)^(-s) := by
    rw [← dyadic_partial,← Ico_add_one_right_eq_Icc,sum_Ico_succ_top hm]
  rw [zeta_truncation (by linarith : 0 < s.re) hne hm,he]
  refine (norm_sub_le _ _).trans ?_
  have hp := cut_pole_bound hs ht hm hu'
  have hq := cut_tail_bound hs hs' ht hm hl'
  exact (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h1)) hp)) hq).trans_eq (by ring)

#print axioms dyadic_partial
#print axioms dyadic_truncation
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset

theorem shift_cost {K : ℕ} (hk : 1 ≤ K) {N : ℕ} (hn : 1 ≤ N)
    {t δ : ℝ} (hδ : 0 < δ) (ht : (N:ℝ)^K ≤ t) :
    (N:ℝ)^δ ≤ t^(2*δ/K)*(N:ℝ)^(-δ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K from hk)
  have he : ((N:ℝ)^K)^((2*δ)/(K:ℝ)) * (N:ℝ)^(-δ) = (N:ℝ)^δ := by
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_add hp]
    congr 1
    field_simp
    ring
  exact he.ge.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) ht (by positivity)) (by positivity))

theorem unified_envelope {K : ℕ} {δ : ℝ}
    (hk : 1 ≤ K) (hδ : 0 < δ) (hd : δ < 1/16)
    {s : ℂ} (hs : 1-δ ≤ s.re) (ht : 1 ≤ |s.im|)
    (ho : ∀ N : ℕ, 1 ≤ N → |s.im| ≤ (N:ℝ)^K → OscRange K δ N)
    {N : ℕ} (hn : 1 ≤ N) (hl : (N:ℝ) ≤ |s.im|^4) :
    ‖zetaBlock s N‖ ≤ |s.im|^(2*δ/K)*(N:ℝ)^(-δ) := by
  rcases le_total ((N:ℝ)^K) |s.im| with hu|hu
  · refine (zetaBlock_basic s hn (by linarith)).trans (le_trans ?_ (shift_cost hk hn hδ hu))
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact (zetaBlock_small s hn hd hs (ho N hn hu) hl hu).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow ht (by positivity)))

#print axioms unified_envelope
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter

structure ThinStrip (K : ℕ) where
  r : ℝ
  A : ℝ
  B : ℝ
  hk : 1 ≤ K
  hr : 0 < r
  hr' : r < 1/16
  hA : 1 ≤ A
  hB : 1 ≤ B
  bound : ∀ s : ℂ, 1-r ≤ s.re → s.re ≤ 2 → B ≤ |s.im| →
    ‖riemannZeta s‖ ≤ A*|s.im|^(2*r/K)

theorem block_collect {s : ℂ} {J : ℕ} {v U : ℝ} (hv : 0 < v) (hv' : v < 1)
    (hu : 0 ≤ U) (h : ∀ j ∈ range J, ‖zetaBlock s (2^j)‖ ≤ U*v^j) :
    ‖∑ j ∈ range J, zetaBlock s (2^j)‖ ≤ U*(1-v)⁻¹ := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum, ← tsum_geometric_of_lt_one hv.le hv']
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one hv.le hv').sum_le_tsum _ (fun _ _ => by positivity)) hu

def stripCoeff (δ : ℝ) := (1-(2:ℝ)^(-δ))⁻¹+9

theorem build_thin_strip {K : ℕ} (hk : 1 ≤ K) {δ B : ℝ} (hδ : 0 < δ)
    (hd : δ < 1/16) (hb : 1 ≤ B)
    (ho : ∀ N : ℕ, 1 ≤ N → B ≤ (N:ℝ)^K → OscRange K δ N) :
    ∃ G : ThinStrip K, G.r = δ ∧ G.A = stripCoeff δ ∧ G.B = B := by
  let v := (2:ℝ)^(-δ)
  have hv : 0 < v := by unfold v;positivity
  have hv' : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨⟨δ,(1-v)⁻¹+9,B,hk,hδ,hd,?_,hb,?_⟩,rfl,rfl,rfl⟩
  · linarith [inv_pos.mpr (sub_pos.mpr hv')]
  intro s hs hs' ht
  have ht1 := hb.trans ht
  obtain ⟨J,hJ,hJ'⟩ := exists_nat_pow_near (show 1 ≤ |s.im|^2 from one_le_pow₀ ht1) (by norm_num : (1:ℝ) < 2)
  have hu : (2:ℝ)^(J+1) ≤ 2*|s.im|^2 := by rw [pow_succ'];gcongr
  refine (dyadic_truncation (by linarith : 1/2 ≤ s.re) hs' ht1 hJ'.le hu).trans ?_
  let U := |s.im|^(2*δ/K)
  have hu1 : 1 ≤ U := Real.one_le_rpow ht1 (by positivity)
  have hg (j : ℕ) (hj : j ∈ range (J+1)) :
      ‖zetaBlock s (2^j)‖ ≤ U*v^j := by
    have h2 : (2:ℝ)^j ≤ |s.im|^4 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ
        (mem_range.mp hj))).trans (hJ.trans (pow_le_pow_right₀ ht1 (by decide)))
    have he := unified_envelope hk hδ hd hs ht1 (fun N hn h => ho N hn (ht.trans h))
      (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide)) (by simpa using h2)
    push_cast at he
    unfold v U
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (-δ),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact he
  refine (add_le_add (block_collect hv hv' (by linarith : 0 ≤ U) hg) le_rfl).trans ?_
  change U * (1-v)⁻¹ + 9 ≤ ((1-v)⁻¹ + 9)*U
  linarith

theorem thin_strip {K : ℕ} (hk : 1 ≤ K) : Nonempty (ThinStrip K) := by
  obtain ⟨δ,hδ,hd,h⟩ := osc_power K
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 h
  have ho : ∀ N : ℕ, 1 ≤ N → max 1 ((N₀:ℝ)^K) ≤ (N:ℝ)^K → OscRange K δ N := by
    intro N _ hN
    apply hN₀
    exact_mod_cast (pow_le_pow_iff_left₀ (Nat.cast_nonneg (α := ℝ) N₀) (Nat.cast_nonneg N)
      (by omega : K ≠ 0)).mp ((le_max_right _ _).trans hN)
  obtain ⟨G,_⟩ := build_thin_strip hk hδ hd (le_max_left _ _) ho
  exact ⟨G⟩

#print axioms build_thin_strip
#print axioms block_collect
#print axioms thin_strip
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ArithmeticFunction Metric
open scoped LSeries.notation ArithmeticFunction.Moebius

theorem zeta_center_lower {w : ℂ} {a : ℝ} (ha : 0 < a) (hw : w.re = 1+a) :
    1 ≤ dirMajor (1+a) * ‖riemannZeta w‖ := by
  have hs : 1 < w.re := by linarith
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  have hm : ‖LSeries ↗μ w‖ ≤ dirMajor (1+a) := by
    apply bounded_dir_series (by linarith) hw.ge
    intro n
    norm_cast
    exact abs_moebius_le_one
  calc
    1 = ‖LSeries ↗μ w‖ * ‖riemannZeta w‖ := by rw [mul_comm, ← norm_mul, he, norm_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)

theorem logSize_lower {T : ℝ} (hT : 0 ≤ T) :
    2*Real.log (1+2*(T+1)) ≤ logSize T := by
  have h1 : 1 ≤ 100*dirMajor 2 := by linarith [dirMajor_one 2]
  unfold logSize logMax diskMax
  rw [Real.log_mul (by linarith) (by positivity),Real.log_pow]
  norm_num
  linarith [Real.log_nonneg h1,Real.log_nonneg (dirMajor_one 2)]

variable {K : ℕ} (G : ThinStrip K)

def ThinStrip.point (t : ℝ) (z : ℂ) := line (1+G.r) t + G.r*z
def ThinStrip.fn (t : ℝ) (z : ℂ) := riemannZeta (G.point t z)
def ThinStrip.major (T : ℝ) := G.A*(1+2*(T+1))^(2*G.r/K)
def ThinStrip.cost := Real.log G.A + Real.log (dirMajor (1+G.r)) + 1

theorem ThinStrip.coords (t : ℝ) (z : ℂ) :
    (G.point t z).re = 1+G.r+G.r*z.re ∧ (G.point t z).im = t+G.r*z.im := by
  simp [ThinStrip.point,add_re,add_im,line_re,line_im,mul_re,mul_im]

theorem ThinStrip.bounds {t T : ℝ} (ht : G.B+1 ≤ |t|) (hT : |t| ≤ 2*(T+1))
    {z : ℂ} (hz : ‖z‖ ≤ 3/2) :
    1-G.r ≤ (G.point t z).re ∧ (G.point t z).re ≤ 2 ∧
    G.B ≤ |(G.point t z).im| ∧ |(G.point t z).im| ≤ 1+2*(T+1) := by
  have hp := G.hr
  have hu := G.hr'
  rw [(G.coords t z).1,(G.coords t z).2]
  have h1 := abs_le.mp ((abs_re_le_norm z).trans hz)
  have h2 : |G.r*z.im| ≤ 1 := by
    rw [abs_mul,abs_of_pos hp]
    nlinarith [(abs_im_le_norm z).trans hz]
  have h3 := abs_add_le t (G.r*z.im)
  have h4 := abs_sub_abs_le_abs_sub t (t+G.r*z.im)
  rw [show t-(t+G.r*z.im) = -(G.r*z.im) by ring,abs_neg] at h4
  refine ⟨by nlinarith [h1.1],by nlinarith [h1.2],?_,by linarith⟩
  linarith

theorem ThinStrip.good {t T : ℝ} (ht : G.B+1 ≤ |t|) (hT : |t| ≤ 2*(T+1)) :
    DiskGood (G.fn t) (G.major T) := by
  have hp := G.hr
  have hB := G.hB
  constructor
  · intro z hz
    have h := (G.bounds ht hT (mem_closedBall_zero_iff.mp hz)).2.2.1
    have h1 : G.point t z ≠ 1 := by intro he;rw [he,one_im,abs_zero] at h;linarith
    have he : DifferentiableAt ℂ (G.point t) z := by unfold ThinStrip.point;fun_prop
    exact ((differentiableAt_riemannZeta h1).comp z he).differentiableWithinAt
  · intro z hz
    obtain ⟨h,h',hl,hu⟩ := G.bounds ht hT hz
    exact (G.bound _ h h' hl).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hu (by positivity)) (zero_le_one.trans G.hA))
  · intro z _ hz
    apply riemannZeta_ne_zero_of_one_le_re
    rw [(G.coords t z).1]
    nlinarith

#print axioms zeta_center_lower
#print axioms logSize_lower
#print axioms ThinStrip.good
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex

variable {K : ℕ} (G : ThinStrip K)

theorem ThinStrip.cost_bound {t T : ℝ} (ht : G.B+1 ≤ |t|) (hT : |t| ≤ 2*(T+1))
    (hT' : 0 ≤ T) :
    diskCost (G.fn t) (G.major T) + 1 ≤ G.cost + G.r/K*logSize T := by
  have he : 1 ≤ dirMajor (1+G.r)*‖G.fn t 0‖ := by
    unfold ThinStrip.fn ThinStrip.point
    rw [mul_zero,add_zero]
    exact zeta_center_lower G.hr (line_re _ _)
  have hl := Real.log_nonneg he
  rw [Real.log_mul (dirMajor_pos _).ne' (norm_ne_zero_iff.mpr (G.good ht hT).center)] at hl
  have ha := zero_lt_one.trans_le G.hA
  have hr := G.hr
  have hm := mul_le_mul_of_nonneg_left (logSize_lower hT') (show 0 ≤ G.r/K by positivity)
  unfold diskCost ThinStrip.major ThinStrip.cost
  rw [Real.log_mul ha.ne' (by positivity),Real.log_rpow (by positivity),
    show 2*G.r/K = 2*(G.r/K) by ring]
  linarith only [hm,hl]

theorem ThinStrip.slide_at (t a : ℝ) :
    G.point t (slide a) = line (1+G.r*a) t := by
  unfold ThinStrip.point slide line
  push_cast
  ring

theorem ThinStrip.gap_eq {a : ℝ} (t : ℝ) :
    logGap (G.fn t) (slide (a/G.r)) (slide (2*(a/G.r))) =
      zlog (1+a) t - zlog (1+2*a) t := by
  have hr := G.hr
  unfold logGap ThinStrip.fn
  rw [G.slide_at,G.slide_at,mul_div_cancel₀ _ hr.ne',
    show G.r*(2*(a/G.r)) = 2*a by field_simp]
  rfl

theorem ThinStrip.gap {t T a : ℝ} (ht : G.B+1 ≤ |t|) (hT : |t| ≤ 2*(T+1))
    (hT' : 0 ≤ T) (ha : 0 < a) (ha' : a/G.r < 1/8) :
    zlog (1+a) t - zlog (1+2*a) t ≤ 300*(a/G.r)*(G.cost+G.r/K*logSize T) := by
  have hq := div_pos ha G.hr
  have hg := (G.good ht hT).gap (slide_pair hq ha')
  rw [G.gap_eq, slide_sub, show 2*(a/G.r)-a/G.r = a/G.r by ring, abs_of_pos hq] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (G.cost_bound ht hT hT') (by positivity))

theorem ThinStrip.root {t T a β : ℝ} (ht : G.B+1 ≤ |t|) (hT : |t| ≤ 2*(T+1))
    (hT' : 0 ≤ T) (ha : 0 < a) (ha' : a/G.r < 1/8)
    (hb : 1-a/8 ≤ β) (hb' : β ≤ 1) (hz : riemannZeta (line β t) = 0) :
    zlog (1+a) t - zlog (1+2*a) t + Real.log (9/5) ≤
      300*(a/G.r)*(G.cost+G.r/K*logSize T) := by
  have hp := G.hr
  have hq := div_pos ha hp
  let y := 1+(β-1)/G.r
  have hy : 1-a/G.r/8 ≤ y := by
    unfold y
    field_simp
    linarith
  have hy' : y ≤ 1 := by
    unfold y
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb') hp.le]
  have hw : G.fn t (slide (y-1)) = 0 := by
    rw [ThinStrip.fn,G.slide_at,show 1+G.r*(y-1) = β by unfold y;field_simp;ring]
    exact hz
  have hr : ‖slide (y-1)‖ < 5/4 := by
    rw [slide, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hg := (G.good ht hT).gap_root (slide_pair hq ha') hw hr
  rw [G.gap_eq,slide_sub (2*(a/G.r)) (a/G.r),show 2*(a/G.r)-a/G.r = a/G.r by ring,
    abs_of_pos hq] at hg
  exact (add_le_add le_rfl (slide_root_gain hq hy hy')).trans
    (hg.trans (mul_le_mul_of_nonneg_left (G.cost_bound ht hT hT') (by positivity)))

#print axioms ThinStrip.cost_bound
#print axioms ThinStrip.gap
#print axioms ThinStrip.root
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Topology

variable {K : ℕ} (G : ThinStrip K)

def ThinStrip.fixedCost := 900*logMax 0 + 1500*G.cost/G.r

theorem ThinStrip.margin {t T a β : ℝ} (ht : G.B+1 ≤ |t|) (hT : |t| ≤ T+1)
    (hT' : 0 ≤ T) (ha : 0 < a) (ha0 : a < 1/8) (ha' : a/G.r < 1/8)
    (hb : 1-a/8 ≤ β) (hb' : β ≤ 1) (hz : riemannZeta (line β t) = 0) :
    gapMargin ≤ a*G.fixedCost + 1500*(a*logSize T)/K := by
  have hp := G.hr
  have hh : |2*t| = 2*|t| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hg := G.root ht (by linarith : |t| ≤ 2*(T+1)) hT' ha ha' hb hb' hz
  have hx := G.gap (by linarith [abs_nonneg t] : G.B+1 ≤ |2*t|) (by linarith : |2*t| ≤ 2*(T+1)) hT' ha ha'
  have h0 := shiftGap_le ha ha0 (show |(0:ℝ)| ≤ 0 by simp)
  rw [shiftGap_eq ha 0,poleGap_zero ha] at h0
  have he := triad_antitone (by linarith : 1 < 1+a) (by linarith : 1+a ≤ 1+2*a) t
  unfold triad at he
  have hi : gapMargin ≤ 900*a*logMax 0 + 1500*(a/G.r)*(G.cost+G.r/K*logSize T) := by
    unfold gapMargin
    linarith only [hg,hx,h0,he]
  refine hi.trans_eq ?_
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K from G.hk)
  unfold ThinStrip.fixedCost
  field_simp
  ring

theorem width_vanish (c : ℝ) : Tendsto (width c) atTop (𝓝 0) := by
  have hg : Tendsto logSize atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop x]
      with T ht hx
    have hp := zero_lt_one.trans_le ht
    have he := Real.log_le_log hp (by linarith : T ≤ 1+2*(T+1))
    linarith [logSize_lower hp.le,Real.log_nonneg ht]
  exact tendsto_const_nhds.div_atTop hg

#print axioms ThinStrip.margin
#print axioms width_vanish
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Topology

theorem widen_at {K : ℕ} (G : ThinStrip K) {c c₀ T : ℝ} (hc : 0 < c)
    (hf : InZone c₀) (hT : 0 ≤ T) (ha0 : width c T < 1/8)
    (hr : width c T < G.r/8) (hl : width c T < width c₀ G.B)
    (hu : width c T * G.fixedCost + 1500*c/K < gapMargin) : WideAt c T := by
  have hG := G.hr
  have hB : 0 ≤ G.B := zero_le_one.trans G.hB
  have ha := width_pos hT hc
  refine ⟨ha0,fun s hs hb => ?_⟩
  by_cases hh : |s.im| ≤ G.B+1
  · exact hf G.B hB s hh (by linarith)
  by_cases hs1 : 1 ≤ s.re
  · exact regularZeta_ne_line hs1
  intro hz
  have he : line s.re s.im = s := Complex.ext (line_re _ _) (line_im _ _)
  have h0 : 0 < s.re := by linarith
  have hne : s ≠ 1 := by intro e;rw [e,one_re] at hs1;exact hs1 le_rfl
  rw [regularZeta_eq (ne_zero_of_re_pos h0) hne] at hz
  have hz' : riemannZeta (line s.re s.im) = 0 := by
    rw [he]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hma := G.margin (lt_of_not_ge hh).le hs hT ha ha0
    ((div_lt_iff₀ hG).mpr (by linarith)) hb (le_of_not_ge hs1) hz'
  rw [show width c T * logSize T = c from
    div_mul_cancel₀ _ (zero_lt_one.trans_le (logSize_one hT)).ne'] at hma
  exact (not_lt.mpr hma) hu

theorem wide_log_zone {c : ℝ} (hc : 0 < c) : ∀ᶠ T : ℝ in atTop, WideAt c T := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1500*c/gapMargin)
  have hm := gapMargin_pos
  have hk0 : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have hk : 0 < K := by exact_mod_cast hk0
  obtain ⟨G⟩ := thin_strip hk
  have hG := G.hr
  obtain ⟨c₀,hc₀,_,hf⟩ := exists_log_zone
  have hB : 0 ≤ G.B := zero_le_one.trans G.hB
  have h1 : 1500*c/K < gapMargin := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hm] at hK
    linarith
  have hg : Tendsto (fun T => width c T * G.fixedCost + 1500*c/K) atTop
      (𝓝 (1500*c/K)) := by
    simpa only [zero_mul,zero_add] using ((width_vanish c).mul_const G.fixedCost).add_const
      (1500*c/K)
  filter_upwards [eventually_ge_atTop 0,
    (width_vanish c).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    (width_vanish c).eventually (gt_mem_nhds (show 0 < G.r/8 by positivity)),
    (width_vanish c).eventually (gt_mem_nhds (width_pos hB hc₀)),
    hg.eventually (gt_mem_nhds h1)] with T hT ha0 hr hl hu
  exact widen_at G hc hf hT ha0 hr hl hu

#print axioms widen_at
#print axioms wide_log_zone
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem arbitrary_band {c : ℝ} (hc : 0 < c) : Nonempty (Band c) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (wide_log_zone hc)
  exact ⟨⟨max 0 T,le_max_left _ _,fun t ht => hT t ((le_max_right _ _).trans ht)⟩⟩

theorem all_log_rates (k : ℝ) (hk : 0 < k) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ) / (B h N : ℝ)| ≤ Real.exp (-(k*h/(1+Real.log h))) := by
  let c := k*(80*sizeConst)/Real.log 2
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  have hc : 0 < c := by unfold c;positivity
  have he : logRateConst c = k := by
    unfold logRateConst c
    rw [div_mul_cancel₀ _ h2.ne',mul_div_cancel_right₀ _ (by positivity)]
  obtain ⟨W⟩ := arbitrary_band hc
  simpa only [he] using band_rows hc W

#check osc_power
#check thin_strip
#check wide_log_zone
#check all_log_rates

#print axioms arbitrary_band
#print axioms all_log_rates
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem freqScale_ge (K : ℕ) : 32 ≤ freqScale K := by
  unfold freqScale
  linarith [show 1 ≤ (6:ℝ)^(16*K) from one_le_pow₀ (by norm_num)]

theorem freqScale_dom (K : ℕ) : (((16*K+2:ℕ):ℝ)) ≤ freqScale K := by
  have h (n : ℕ) : (n:ℝ)+1 ≤ 6^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh := h (16*K)
  push_cast at hh ⊢
  unfold freqScale
  linarith [Nat.cast_nonneg (α := ℝ) K]

theorem freqScale_K (K : ℕ) : (K:ℝ) ≤ freqScale K := by
  have hh := freqScale_dom K
  push_cast at hh
  linarith [Nat.cast_nonneg (α := ℝ) K]

theorem freqScale_tendsto : Tendsto freqScale atTop atTop :=
  tendsto_atTop_mono freqScale_K tendsto_natCast_atTop_atTop

theorem log_envelope_bound (K : ℕ) : Real.log (logEnvelope (16*K)) ≤ (freqScale K)^3 := by
  let k := 16*K
  let q := freqScale K
  have hq : 32 ≤ q := freqScale_ge K
  have h1 : 1 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have he : ((k+2:ℕ):ℝ) ≤ q := freqScale_dom K
  have hi : ((k+1:ℕ):ℝ) ≤ q := (Nat.cast_le.mpr (by omega : k+1 ≤ k+2)).trans he
  have hh : logEnvelope k ≤ 3*q^(k+2) := by
    have hf : (Nat.factorial (k+1):ℝ) ≤ q^(k+2) := by
      calc
        _ ≤ ((k+1:ℕ):ℝ)^(k+1) := by exact_mod_cast Nat.factorial_le_pow (k+1)
        _ ≤ q^(k+1) := pow_le_pow_left₀ (by positivity) hi _
        _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ q) (k+2)
    unfold logEnvelope
    linarith [show 1 ≤ q^(k+2) from one_le_pow₀ h1]
  refine (Real.log_le_log (by unfold logEnvelope;positivity) hh).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h2 : ((k+2:ℕ):ℝ) * Real.log q ≤ q*q :=
    mul_le_mul he (by linarith [Real.log_le_sub_one_of_pos hp])
      (Real.log_nonneg h1) hp.le
  change Real.log 3 + _ ≤ q^3
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    mul_le_mul_of_nonneg_right hq (sq_nonneg q),show 1 ≤ q^2 from one_le_pow₀ h1]

#print axioms freqScale_tendsto
#print axioms log_envelope_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem freq_log_lower {K N : ℕ} (hn : 1 ≤ N)
    (ht : Real.exp ((freqScale K)^6) ≤ (N:ℝ)^K) :
    (freqScale K)^5 ≤ Real.log N := by
  have hq := freqScale_ge K
  have hp : 0 < freqScale K := by linarith
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have he := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp,Real.log_pow] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← pow_succ']
  exact he.trans (mul_le_mul_of_nonneg_right (freqScale_K K) (Real.log_nonneg hN))

theorem freq_range {K N : ℕ} (hn : 1 ≤ N)
    (ht : Real.exp ((freqScale K)^6) ≤ (N:ℝ)^K) :
    OscRange K (1/freqScale K) N := by
  let q := freqScale K
  have hQ : 32 ≤ q := freqScale_ge K
  have hq : 1 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have he : q^5 ≤ Real.log N := freq_log_lower hn ht
  have h3 : 16*q^3 ≤ Real.log N := by
    refine le_trans ?_ he
    linarith [mul_le_mul_of_nonneg_right (show 16 ≤ q by linarith) (pow_nonneg hp.le 3),
      pow_le_pow_right₀ hq (by decide : 4 ≤ 5)]
  apply osc_power_at K N hn
  · rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hN]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      le_self_pow₀ hq (by decide : (3:ℕ) ≠ 0)]
  · rw [← Real.log_le_log_iff (by unfold logEnvelope;positivity) (by positivity),Real.log_rpow hN]
    linarith [show Real.log (logEnvelope (16*K)) ≤ q^3 from log_envelope_bound K]
  · rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hN]
    change Real.log 2 ≤ 2*(1/q)*Real.log N
    rw [← mul_div_assoc, div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hp.le,
      le_self_pow₀ hq (by decide : (5:ℕ) ≠ 0)]

theorem controlled_strip {K : ℕ} (hk : 1 ≤ K) :
    ∃ G : ThinStrip K, G.r = 1/freqScale K ∧ G.A = stripCoeff (1/freqScale K) ∧
      G.B = Real.exp ((freqScale K)^6) := by
  have hh := freqScale_ge K
  have hp : 0 < freqScale K := by linarith
  refine build_thin_strip hk (by positivity) ?_ (Real.one_le_exp (by positivity)) ?_
  · rw [div_lt_div_iff₀ hp (by norm_num)]
    linarith
  · exact fun _ hn => freq_range hn

#print axioms freq_range
#print axioms controlled_strip
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem price_exp {x : ℝ} (hx : 0 < x) :
    (1-Real.exp (-x))⁻¹ ≤ 1 + 1/x := by
  have hh : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hn := hx.trans_le hh
  have hp := Real.exp_pos x
  have he : 1-Real.exp (-x) = (Real.exp x - 1)/Real.exp x := by
    rw [Real.exp_neg];field_simp
  rw [he,inv_div,show Real.exp x / (Real.exp x - 1) =
    1 + 1/(Real.exp x - 1) by field_simp;ring]
  exact add_le_add le_rfl (one_div_le_one_div_of_le hx hh)

theorem price_coeff {q : ℝ} (hq : 1 ≤ q) :
    stripCoeff (1/q) ≤ (10+1/Real.log 2)*q := by
  have hp := zero_lt_one.trans_le hq
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := price_exp (show 0 < Real.log 2*(1/q) by positivity)
  rw [show 1/(Real.log 2*(1/q))=1/Real.log 2*q by field_simp] at h
  unfold stripCoeff
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_neg]
  linarith

def priceConst := 900*logMax 0 + 1500*(38+1/Real.log 2)

theorem priceConst_pos : 0 < priceConst := by
  have h := zero_lt_one.trans_le (logMax_one le_rfl)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold priceConst
  positivity

theorem price_bound {K : ℕ} (G : ThinStrip K) {q : ℝ} (hq : 1 ≤ q)
    (hr : G.r = 1/q) (ha : G.A = stripCoeff (1/q)) :
    G.fixedCost ≤ priceConst*q^2 := by
  have hp := zero_lt_one.trans_le hq
  have hm := dirMajor_near_one G.hr (by linarith [G.hr'])
  rw [hr,← mul_div_assoc,mul_one,div_le_iff₀ hp] at hm
  have hA := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le G.hA))
  have hD := Real.log_le_sub_one_of_pos (dirMajor_pos (1+G.r))
  have hh : G.cost ≤ (38+1/Real.log 2)*q := by
    unfold ThinStrip.cost
    rw [hr] at hD ⊢
    linarith [ha.le.trans (price_coeff hq)]
  have h0 := zero_lt_one.trans_le (logMax_one le_rfl)
  unfold ThinStrip.fixedCost priceConst
  rw [hr,div_div_eq_mul_div,div_one]
  linarith [mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_left (show 1 ≤ q^2 from one_le_pow₀ hq) h0.le]

#print axioms price_coeff
#print axioms price_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

def phaseWidth := gapMargin / 3000

theorem phaseWidth_pos : 0 < phaseWidth := div_pos gapMargin_pos (by norm_num)

theorem phase_remainder {K : ℕ} (hk : 1 ≤ K) :
    1500*(phaseWidth*K)/K = gapMargin/2 := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K from hk)
  unfold phaseWidth
  field_simp
  ring

theorem logSize_dom {T : ℝ} (ht : 1 ≤ T) : Real.log T ≤ logSize T := by
  have h0 := zero_lt_one.trans_le ht
  linarith [Real.log_le_log h0 (show T ≤ 1+2*(T+1) by linarith),
    Real.log_nonneg ht, logSize_lower h0.le]

theorem width_budget {K : ℕ} {T : ℝ}
    (ht : Real.exp (freqScale K ^ 8) ≤ T) :
    width (phaseWidth*K) T * freqScale K ^ 6 ≤ phaseWidth/freqScale K := by
  have hq : 0 < freqScale K := by linarith [freqScale_ge K]
  have ht1 := (Real.one_le_exp (by positivity)).trans ht
  have hh := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hh
  have hu := hh.trans (logSize_dom ht1)
  have hl := zero_lt_one.trans_le (logSize_one (zero_le_one.trans ht1))
  have hb := phaseWidth_pos
  rw [width,div_mul_eq_mul_div,div_le_div_iff₀ hl hq]
  calc
    _ ≤ phaseWidth * freqScale K * freqScale K ^ 6 * freqScale K := by
      gcongr
      exact freqScale_K K
    _ = phaseWidth * freqScale K ^ 8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu hb.le

theorem low_price {q : ℝ} (hq : 1 ≤ q) :
    logSize (Real.exp (q^6)) ≤ 4*sizeConst*q^6 := by
  have h1 : 0 < q := by linarith
  have hm := logSize_refine (Real.one_le_exp (by positivity : 0 ≤ q^6))
  rw [Real.log_exp] at hm
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ q^6 from one_le_pow₀ hq)
    (by linarith [sizeConst_ge] : 0 ≤ sizeConst)]

#print axioms width_budget
#print axioms low_price
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Topology

theorem phase_wide {c₀ : ℝ} (hf : InZone c₀)
    {K : ℕ} (hk : 1 ≤ K)
    (h1 : phaseWidth/freqScale K < 1/8)
    (h2 : phaseWidth/freqScale K < c₀/(4*sizeConst))
    (h3 : phaseWidth/freqScale K < (gapMargin/2)/priceConst)
    {T : ℝ} (ht : Real.exp (freqScale K ^ 8) ≤ T) :
    WideAt (phaseWidth*K) T := by
  let q := freqScale K
  let a := width (phaseWidth*K) T
  have hq : 1 ≤ q := by unfold q;linarith [freqScale_ge K]
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hT := (Real.exp_pos _).trans_le ht
  have hK : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K from hk)
  have hc := mul_pos phaseWidth_pos hK
  have ha : 0 < a := width_pos hT.le hc
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  obtain ⟨G,hr,hA,hB⟩ := controlled_strip hk
  have h := width_budget ht
  have hq6 : a*q^6 < 1/8 := h.trans_lt h1
  have hq1 : a*q ≤ a*q^6 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hq (by decide)) ha.le
  have hq2 : a*q^2 ≤ a*q^6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) ha.le
  refine widen_at G hc hf hT.le ?_ ?_ ?_ ?_
  · exact (le_mul_of_one_le_right ha.le hq).trans_lt (hq1.trans_lt hq6)
  · rw [hr,div_right_comm]
    exact (lt_div_iff₀ hp).mpr (hq1.trans_lt hq6)
  · have h4 : a*q^6*(4*sizeConst) < c₀ :=
      (lt_div_iff₀ (by positivity)).mp (h.trans_lt h2)
    change a < c₀/logSize G.B
    rw [lt_div_iff₀ (zero_lt_one.trans_le (logSize_one (zero_le_one.trans G.hB))),hB]
    exact (mul_le_mul_of_nonneg_left (low_price hq) ha.le).trans_lt
      ((by ring : a*(4*sizeConst*q^6)=a*q^6*(4*sizeConst)).trans_lt h4)
  · have h4 : a*q^6*priceConst < gapMargin/2 :=
      (lt_div_iff₀ priceConst_pos).mp (h.trans_lt h3)
    have h5 : a*G.fixedCost < gapMargin/2 := by
      refine (mul_le_mul_of_nonneg_left (price_bound G hq hr hA) ha.le).trans_lt ?_
      rw [mul_comm priceConst,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hq2 priceConst_pos.le).trans_lt h4
    rw [phase_remainder hk]
    change a*G.fixedCost+gapMargin/2 < gapMargin
    linarith

theorem phase_bands :
    ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧
      ∃ W : Band (phaseWidth*K), W.L = Real.exp (freqScale K ^ 8) := by
  obtain ⟨c,hc,_,hf⟩ := exists_log_zone
  have h0 : Tendsto (fun K => phaseWidth / freqScale K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop freqScale_tendsto
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  have hm := gapMargin_pos
  have hp := priceConst_pos
  filter_upwards [eventually_ge_atTop 1,
    h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    h0.eventually (gt_mem_nhds (by positivity : 0 < c/(4*sizeConst))),
    h0.eventually (gt_mem_nhds (by positivity : 0 < (gapMargin/2)/priceConst))]
    with K hk h1 h2 h3
  exact ⟨hk,⟨_,(Real.exp_pos _).le,fun T => phase_wide hf hk h1 h2 h3⟩,rfl⟩

#print axioms phase_wide
#print axioms phase_bands
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

def logBudget := Real.exp 1 + ‖(1 / (2 * Real.pi) : ℝ)‖ *
  (2*tailMass + 2) * (smoothC 172 * zoneL phaseWidth)

theorem logBudget_pos : 0 < logBudget := by
  have hh := tailMass_nonneg
  have hs := smoothC_pos 172
  have hz := zoneL_pos phaseWidth
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg
    (mul_nonneg (norm_nonneg _) (by linarith)) (mul_nonneg hs.le hz.le))

theorem zoneL_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    zoneL b ≤ zoneL a := by
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  have hc : zoneConst b ≤ zoneConst a := by
    have hb := ha.trans_le hab
    unfold zoneConst
    gcongr
  have hd := dirMajor_pos (3/2)
  have he : 0 < zoneConst b := by linarith [zoneConst_large b]
  unfold zoneL
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hc _) (by positivity)) hc

theorem outer_uniform {c x : ℝ} (hc : phaseWidth ≤ c) (W : Band c)
    (hx : 1 ≤ x) (hl : W.L ≤ x) :
    zoneOuter W * x^2 ≤ (logBudget*2^171)*x^173 := by
  have hp : 0 < x := by linarith
  have hh := tailMass_nonneg
  have hs := smoothC_pos 172
  have hW := W.hL
  have hd := zoneL_pos c
  have ht := zoneL_anti phaseWidth_pos hc
  let u := ‖(1 / (2 * Real.pi) : ℝ)‖ * (2*tailMass + 2)
  have hu : 0 ≤ u := mul_nonneg (norm_nonneg _) (by linarith)
  have hv : zoneFactor W ≤ u * (smoothC 172 * (zoneL phaseWidth * (2*x)^171)) := by
    change u * (smoothC 172 * (zoneL c*(1+W.L)^171)) ≤ _
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hs.le) hu
    exact mul_le_mul ht (pow_le_pow_left₀ (by linarith) (by linarith) 171)
      (by positivity) (zoneL_pos _).le
  have he : Real.exp 1 ≤ Real.exp 1*(2*x)^171 :=
    le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith))
  calc
    _ ≤ (Real.exp 1*(2*x)^171 + u * (smoothC 172 * (zoneL phaseWidth * (2*x)^171))) * x^2 :=
      mul_le_mul_of_nonneg_right (add_le_add he hv) (sq_nonneg x)
    _ = _ := by
      unfold logBudget u
      rw [mul_pow, show (173:ℕ) = 171+2 by decide, pow_add]
      ring

#print axioms zoneL_anti
#print axioms outer_uniform
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem uniform_absorb {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, Real.log (A*x^173) ≤ k*x/(1+Real.log x) := by
  have he := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).def
    (by positivity : 0 < k/348)
  filter_upwards [he, eventually_ge_atTop A, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hh hxl hl
  have hx := hA.trans_le hxl
  change ‖Real.log x ^ (2:ℝ)‖ ≤ k/348 * ‖x ^ (1:ℝ)‖ at hh
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx.le] at hh
  have h1 : Real.log (A*x^173) ≤ 174*Real.log x := by
    rw [Real.log_mul hA.ne' (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_le_log hA hxl]
  refine h1.trans ?_
  rw [le_div_iff₀ (by linarith : 0 < 1+Real.log x)]
  nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ Real.log x)]

theorem rate_increase {c x : ℝ} (hc : phaseWidth ≤ c) (hx : 1 ≤ x) :
    logRateConst phaseWidth*x/(1+Real.log x) ≤ logRateConst c*x/(1+Real.log x) := by
  have h := Real.log_nonneg hx
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  have hp : 0 < x := by linarith
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold logRateConst
  gcongr

theorem uniform_rows :
    ∀ᶠ h : ℕ in atTop, ∀ c : ℝ, phaseWidth ≤ c → ∀ W : Band c, W.L ≤ h →
      ∀ N : ℕ, 2^h ≤ N →
        |(D h N : ℝ) / (B h N : ℝ)| ≤
          Real.exp (-(logRateConst c*h/(1+Real.log h))) := by
  have h0 := logBudget_pos
  have he := tendsto_natCast_atTop_atTop.eventually
    (uniform_absorb (logRateConst_pos phaseWidth_pos) (by positivity : 0 < logBudget*2^171))
  filter_upwards [he,eventually_ge_atTop 688] with h hh hg
  intro c hc W hl N hN
  have hc' := phaseWidth_pos.trans_le hc
  have hx : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hp := zero_lt_one.trans_le hx
  have hr := zoneRate_pos c h
  refine (zone_rows hc' W hl hg hN).trans ((mul_le_mul_of_nonneg_right
    (outer_uniform hc W hx hl) hr.le).trans ?_)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) hr.ne',
    zoneRate,Real.log_exp,Real.log_exp]
  linarith only [hh,logRate_lower hc' hx,rate_increase hc hx]

#print axioms uniform_absorb
#print axioms uniform_rows
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

def phaseBase : ℝ := (32*6^16)^8

theorem phaseBase_gt : 1 < phaseBase := by norm_num [phaseBase]

theorem phaseBase_bound {K : ℕ} (hk : 1 ≤ K) :
    freqScale K ^ 8 ≤ phaseBase ^ K := by
  unfold phaseBase freqScale
  rw [← pow_mul (32*(6:ℝ)^16) 8 K, Nat.mul_comm 8 K, pow_mul _ K 8,
    mul_pow (32:ℝ) _ K,← pow_mul (6:ℝ) 16 K]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 32)
      (by omega : K ≠ 0)) (by positivity)) 8

def phaseRate := logRateConst phaseWidth / (2*Real.log phaseBase)

theorem phaseRate_pos : 0 < phaseRate :=
  div_pos (logRateConst_pos phaseWidth_pos) (mul_pos (by norm_num) (Real.log_pos phaseBase_gt))

theorem phase_select (M : ℕ) : ∀ᶠ x : ℝ in atTop, ∃ K : ℕ, M ≤ K ∧ 1 ≤ K ∧
    Real.exp (freqScale K ^ 8) ≤ x ∧ phaseRate*Real.log (Real.log x) ≤
      logRateConst (phaseWidth*K) := by
  have h1 := phaseBase_gt
  have hp := zero_lt_one.trans h1
  have h2 := Real.log_pos h1
  have hc := logRateConst_pos phaseWidth_pos
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (phaseBase^(max M 1)),
    eventually_ge_atTop 1] with x hx hx1
  have hL : 1 ≤ Real.log x := (one_le_pow₀ h1.le).trans hx
  obtain ⟨K,hK,hK'⟩ := exists_nat_pow_near hL h1
  have hM : max M 1 ≤ K := by
    by_contra! h
    exact hK'.not_ge ((pow_le_pow_right₀ h1.le h).trans hx)
  have hk : 1 ≤ K := by omega
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  refine ⟨K,by omega,hk,?_,?_⟩
  · rw [← Real.le_log_iff_exp_le (zero_lt_one.trans_le hx1)]
    exact (phaseBase_bound hk).trans hK
  have hh := Real.log_le_log (zero_lt_one.trans_le hL) hK'.le
  rw [Real.log_pow,Nat.cast_succ] at hh
  have hy : Real.log (Real.log x) ≤ 2*K*Real.log phaseBase :=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith) h2.le)
  have he : logRateConst (phaseWidth*K) = logRateConst phaseWidth*K := by
    unfold logRateConst;ring
  rw [he,phaseRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hy hc.le]

#print axioms phaseBase_bound
#print axioms phaseRate_pos
#print axioms phase_select
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem dyadic_loglog_rate :
    ∃ k : ℝ, 0 < k ∧ ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ) / (B h N : ℝ)| ≤
        Real.exp (-(k*Real.log (Real.log h)*h/(1+Real.log h))) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 phase_bands
  obtain ⟨R,hR⟩ := eventually_atTop.1 uniform_rows
  obtain ⟨P,hP⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (phase_select M))
  refine ⟨phaseRate,phaseRate_pos,max (max 3 P) R,by omega,?_⟩
  intro h hh N hN
  obtain ⟨K,hK,hk,hl,he⟩ := hP h (by omega)
  obtain ⟨_,W,hW⟩ := hM K hK
  have hc : phaseWidth ≤ phaseWidth*K := le_mul_of_one_le_right phaseWidth_pos.le
    (by exact_mod_cast hk)
  have ha : W.L ≤ (h:ℝ) := hW.le.trans hl
  have hlog : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))
  refine (hR h (by omega) _ hc W ha N hN).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg h)) (by linarith)

#check phase_bands
#check phase_select
#check dyadic_loglog_rate

#print axioms dyadic_loglog_rate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem integer_order_lower {h r : ℕ} (hl : 1 ≤ Real.log h) (hh : 1 ≤ Real.log (Real.log h))
    (hr : 1 ≤ r) (hu : h ≤ r^r) :
    1 + Real.log h ≤ 2*r*Real.log (Real.log h) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < (h:ℝ) := by
    by_contra! hn
    rw [show (h:ℝ)=0 by linarith [Nat.cast_nonneg (α := ℝ) h],Real.log_zero] at hl
    linarith
  have he : Real.log (h:ℝ) ≤ r*Real.log r := by
    have hm := Real.log_le_log hp (show (h:ℝ) ≤ (r:ℝ)^r by exact_mod_cast hu)
    rwa [Real.log_pow] at hm
  rcases le_total (r:ℝ) (Real.log h) with ht|ht
  · linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hr') ht)
      (Nat.cast_nonneg r)]
  · linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)]

theorem integer_exponent {k : ℝ} {C h r : ℕ} (hC : 2*Real.log 2 ≤ k*C)
    (hl : 1 ≤ Real.log h) (hh : 1 ≤ Real.log (Real.log h))
    (hr : 1 ≤ r) (hu : h ≤ r^r) :
    (2:ℝ)^h * Real.exp (-(k*Real.log (Real.log h)*h/(1+Real.log h)))^(C*r) ≤ 1 := by
  have he := integer_order_lower hl hh hr hu
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h1 := mul_le_mul_of_nonneg_left he hp.le
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (r:ℝ)*Real.log (Real.log h)
    from mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have h3 : (1 + Real.log h) * Real.log 2 ≤ k*C*r*Real.log (Real.log h) := by
    linarith only [h1,h2]
  rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,Real.log_one,Nat.cast_mul]
  have h0 : 0 < 1 + Real.log h := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) h),h3]

#print axioms integer_order_lower
#print axioms integer_exponent
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

theorem dyadic_integer_rate :
    ∃ C H : ℕ, 1 ≤ C ∧ 1 ≤ H ∧ ∀ h ≥ H, ∀ r : ℕ, 1 ≤ r → h ≤ r^r →
      ∀ N : ℕ, 2^h ≤ N →
        (2:ℤ)^h * |D h N|^(C*r) ≤ (B h N)^(C*r) := by
  obtain ⟨k,hk,H,hH,hb⟩ := dyadic_loglog_rate
  obtain ⟨C,hC⟩ := exists_nat_gt (2*Real.log 2 / k)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 < C := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hC)
  have hr : Tendsto (fun h : ℕ => Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hr.eventually_ge_atTop 1).and
    ((Real.tendsto_log_atTop.comp hr).eventually_ge_atTop 1))
  refine ⟨C,max H M,hc,by omega,?_⟩
  intro h hh r hr' hu N hN
  have h' := hb h (by omega) N hN
  have h0 : 0 < N := (by positivity : 0 < 2^h).trans_le hN
  have hp : 0 < (B h N:ℝ) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [B_cast]
    exact baseRow_pos _ _
  obtain ⟨hl,hll⟩ := hM h (by omega)
  have he := integer_exponent ((div_lt_iff₀ hk).mp hC |>.le.trans_eq (mul_comm _ _))
    hl hll hr' hu
  have hd := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h' (C*r))
    (by positivity : (0:ℝ) ≤ 2^h)).trans he
  rw [abs_div,abs_of_pos hp,div_pow,← mul_div_assoc,div_le_one (by positivity)] at hd
  exact_mod_cast hd

#check dyadic_integer_rate

#print axioms dyadic_integer_rate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset

def rejected (m L h : ℕ) : Finset ℕ :=
  (Icc 1 (h/L)).filter fun j =>
    (B h (j*2^h))^(2*m) < ((2:ℤ)^h)^(m-1) * (max (D h (j*2^h)) 0)^(2*m)

theorem residue_grid {m L h d a : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hd' : d ≤ L)
    (ha : a < d) (hmiss : a ∉ (rejected m L h).image (fun j => j % d)) :
    GridAt m L h := by
  refine ⟨d*2^h,(d-a)*2^h,Nat.mul_pos hd (by positivity),
    Nat.mul_le_mul_right _ hd',?_⟩
  intro n hn hn'
  obtain ⟨k,hk⟩ := hn'
  have he : 2^h ∣ n+1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left (2^h) (d-a))).mpr
    rw [← Nat.add_assoc,hk]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨j,hj⟩ := he
  have hj0 : 1 ≤ j := by
    by_contra! hx
    rw [show j=0 by omega,mul_zero] at hj
    omega
  have hj1 : j ≤ h/L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^h)
    rw [← hj]
    omega
  have hid : (d-a)+j=d*k := by
    apply Nat.mul_left_cancel (by positivity : 0 < 2^h)
    rw [Nat.add_assoc,hj] at hk
    rw [mul_add,mul_comm (2^h) (d-a),hk]
    ring
  have hr : j % d = a := by
    rw [← Nat.add_mod_right j d,show j+d=a+d*k by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha]
  have hh : (2^h:ℤ)^(m-1) * (max (D h (j*2^h)) 0)^(2*m) ≤ (B h (j*2^h))^(2*m) := by
    by_contra! hbad
    exact hmiss (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj0,hj1⟩,hbad⟩,hr⟩)
  rw [Nat.mul_comm j,← hj] at hh
  have hb : 0 ≤ (B h (n+1):ℝ) := by unfold B; positivity
  rw [← D_cast,← B_cast,← exponent_bridge hm (by positivity) hb]
  exact_mod_cast hh

theorem fewer_grid {m L h : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (he : (rejected m L h).card < L) : GridAt m L h := by
  by_cases hx : ∃ a ∈ range L, a ∉ (rejected m L h).image (fun j => j % L)
  · obtain ⟨a,ha,hmiss⟩ := hx
    exact residue_grid hm hL le_rfl (mem_range.mp ha) hmiss
  push Not at hx
  have hs : range L ⊆ (rejected m L h).image (fun j => j % L) := fun _ h => hx _ h
  have hle := (card_le_card hs).trans card_image_le
  rw [card_range] at hle
  exact False.elim (he.not_ge hle)

#print axioms residue_grid
#print axioms fewer_grid
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Filter

def MovingGrids : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ L : ℕ, 1 ≤ L ∧ GridOften m L

def BoundedErrors : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ L : ℕ, 1 ≤ L ∧
    ∀ᶠ k : ℕ in atTop, ∃ h ≥ k, h ≤ k+L ∧ (rejected m L h).card < L

theorem W_of_moving_grids (hw : MovingGrids) : W := by
  intro m hm
  obtain ⟨L,hL,ht⟩ := hw (2*m) (by omega)
  have hf := grid_right (show 2 ≤ 2*m by omega) hL ht
  have hn : nu (2*m) < nu m := by
    have hh := nu_double (show 1 ≤ m by omega)
    linarith [show (0:ℝ) < 1/(2*((2*m:ℕ):ℝ)) by positivity]
  obtain ⟨H,hH⟩ := eventually_atTop.1 (free_to_twoSided
    (nu_range (show 2 ≤ 2*m by omega)).1.le hf hm hn)
  exact ⟨max H 1,le_max_right _ _,fun h hh => WAt_of_twoSided hm (hH h
    ((le_max_left _ _).trans hh))⟩

theorem BoundedErrors.grids (hw : BoundedErrors) : MovingGrids := by
  intro m hm
  obtain ⟨L,hL,h⟩ := hw m hm
  refine ⟨L,hL,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨v,hv,hle,he⟩ := hk
  exact ⟨v,hv,hle,fewer_grid hm hL he⟩

theorem W.boundedErrors (hw : W) : BoundedErrors := by
  intro m hm
  obtain ⟨H,_,hH⟩ := hw m hm
  refine ⟨1,le_rfl,eventually_atTop.2 ⟨H,fun k hk => ⟨k,le_rfl,by omega,?_⟩⟩⟩
  have he : rejected m 1 k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hin,hbad⟩ := mem_filter.mp hj
    obtain ⟨hj0,hj1⟩ := mem_Icc.mp hin
    rw [Nat.div_one] at hj1
    exact hbad.not_ge (hH k hk j hj0 (by omega))
  simp [he]

theorem moving_grids_iff_RH : MovingGrids ↔ RiemannHypothesis :=
  ⟨fun h => RH_of_W (W_of_moving_grids h),fun h => (W_of_RH h).boundedErrors.grids⟩

theorem bounded_errors_iff_RH : BoundedErrors ↔ RiemannHypothesis :=
  ⟨fun h => moving_grids_iff_RH.mp h.grids,fun h => (W_of_RH h).boundedErrors⟩

theorem forced_residues {m L : ℕ} (hm : 2 ≤ m) (hL : 1 ≤ L)
    {s : ℂ} (hs : nu m ≤ s.re) (hz : riemannZeta s = 0) (M : ℕ) :
    ∃ k ≥ M, ∀ h ≥ k, h ≤ k+L → ∀ d : ℕ, 1 ≤ d → d ≤ L →
      ∀ a < d, a ∈ (rejected m L h).image (fun j => j % d) := by
  by_contra! ht
  refine grid_closed hm hL ?_ hs hz
  refine eventually_atTop.2 ⟨M,fun k hk => ?_⟩
  obtain ⟨h,hh,hle,d,hd,hd',a,ha,hmiss⟩ := ht k hk
  exact ⟨h,hh,hle,residue_grid hm hd hd' ha hmiss⟩

#check moving_grids_iff_RH
#check bounded_errors_iff_RH
#check forced_residues

#print axioms W_of_moving_grids
#print axioms BoundedErrors.grids
#print axioms W.boundedErrors
#print axioms moving_grids_iff_RH
#print axioms bounded_errors_iff_RH
#print axioms forced_residues
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Param (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def angle (w : Param d) (x : Vec d) : ℝ := ∑ i, w i * x i

def wave (w : Param d) (x : Vec d) : ℂ := Complex.exp (angle w x * Complex.I)

theorem wave_zero (w : Param d) : wave w 0 = 1 := by
  simp [wave,angle]

theorem wave_origin (x : Vec d) : wave 0 x = 1 := by
  simp [wave,angle]

theorem wave_norm (w : Param d) (x : Vec d) : ‖wave w x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_shift (w v : Param d) (x : Vec d) :
    wave (w+v) x = wave w x * wave v x := by
  have h : angle (w+v) x = angle w x + angle v x := by
    simp only [angle,Pi.add_apply,add_mul,sum_add_distrib]
  unfold wave
  rw [h,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_add (w : Param d) (x y : Vec d) :
    wave w (x+y) = wave w x * wave w y := by
  have h : angle w (x+y) = angle w x + angle w y := by
    simp only [angle,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
  unfold wave
  rw [h,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_sub (w : Param d) (x y : Vec d) :
    wave w (x-y) = wave w x * conj (wave w y) := by
  have h : angle w (x-y) = angle w x - angle w y := by
    simp only [angle,Pi.sub_apply,Int.cast_sub,mul_sub,sum_sub_distrib]
  unfold wave
  rw [h,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem wave_block {ι : Type} (w : Param d) (A : Finset ι) (f : ι → Vec d) :
    wave w (∑ i ∈ A, f i) = ∏ i ∈ A, wave w (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [wave_zero]
  | @insert x s hx ih => rw [sum_insert hx,prod_insert hx,wave_add,ih]

theorem flip {x : Vec d} (hx : x ≠ 0) : ∃ w : Param d, wave w x = -1 := by
  have he : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := he
  let w : Param d := fun j => if j=i then Real.pi/(x i:ℝ) else 0
  refine ⟨w,?_⟩
  have h : angle w x = Real.pi := by
    unfold angle w
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [if_pos rfl,div_mul_cancel₀ _ (by exact_mod_cast hi)]
    · intro j _ hj
      rw [if_neg hj,zero_mul]
  rw [wave,h,Complex.exp_pi_mul_I]

def Cancels {ι : Type} [Fintype ι] (w : ι → Param d) (S : Finset (Vec d)) : Prop :=
  ∀ x ∈ S, x ≠ 0 → (∑ i, wave (w i) x) = 0

theorem cancel_finite (S : Finset (Vec d)) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty ι ∧ ∃ w : ι → Param d, Cancels w S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,fun _ => 0,by simp [Cancels]⟩
  | @insert x S _ ih =>
    obtain ⟨ι,inst,hn,w,hw⟩ := ih
    let : Nonempty ι := hn
    by_cases hx : x = 0
    · subst x
      refine ⟨ι,inst,hn,w,fun y hy hy0 => hw y ?_ hy0⟩
      exact (mem_insert.mp hy).resolve_left hy0
    obtain ⟨v,hv⟩ := flip hx
    let f : ι × Fin 2 → Param d := fun p => if p.2 = 0 then w p.1 else w p.1 + v
    refine ⟨ι × Fin 2,inferInstance,inferInstance,f,?_⟩
    intro y hy hy0
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,f,if_true,one_ne_zero,if_false,wave_shift,
      sum_add_distrib,← sum_mul]
    rcases mem_insert.mp hy with rfl|h
    · rw [hv,mul_neg_one,add_neg_cancel]
    · rw [hw y h hy0,zero_mul,add_zero]

end Moment

#print axioms Moment.wave_sub
#print axioms Moment.wave_block
#print axioms Moment.flip
#print axioms Moment.cancel_finite
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α β ι : Type} {d : ℕ}

def packet (A : Finset α) (f : α → Vec d) (w : Param d) :=
  ∑ x ∈ A, wave w (f x)

def energy (A : Finset α) (f : α → Vec d) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if f x = f y then (1:ℝ) else 0

def support (A : Finset α) (f : α → Vec d) : Finset (Vec d) :=
  (A ×ˢ A).image (fun p => f p.1 - f p.2)

theorem energy_nonneg (A : Finset α) (f : α → Vec d) :
    0 ≤ energy A f := by
  unfold energy
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split <;> norm_num

theorem packet_norm (A : Finset α) (f : α → Vec d) (w : Param d) :
    ‖packet A f w‖^2 = ∑ x ∈ A, ∑ y ∈ A, (wave w (f x - f y)).re := by
  have he (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [he,packet,wave_sub,map_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum]

theorem packet_total [Fintype ι] {w : ι → Param d} {S : Finset (Vec d)}
    (hw : Cancels w S) {A : Finset α} {f : α → Vec d} (hS : support A f ⊆ S) :
    ∑ i, ‖packet A f (w i)‖^2 = (Fintype.card ι:ℝ) * energy A f := by
  simp only [packet_norm,energy,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases he : f x = f y
  · simp [he,wave_zero]
  have hm : f x - f y ∈ S := hS (mem_image.mpr
    ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  rw [← Complex.re_sum,hw _ hm (sub_ne_zero.mpr he),if_neg he]
  simp

theorem packet_compare {κ : Type} (A : Finset α) (f : α → Vec d) (I : Finset κ)
    (B : κ → Finset β) (g : β → Vec d) (C : ℝ)
    (h : ∀ w, ‖packet A f w‖^2 ≤ C * ∑ k ∈ I, ‖packet (B k) g w‖^2) :
    energy A f ≤ C * ∑ k ∈ I, energy (B k) g := by
  classical
  let S := support A f ∪ I.biUnion (fun k => support (B k) g)
  obtain ⟨ι,inst,hn,w,hw⟩ := cancel_finite S
  let : Nonempty ι := hn
  have hA : support A f ⊆ S := subset_union_left
  have hB (k : κ) (hk : k ∈ I) : support (B k) g ⊆ S := by
    intro z hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,hz⟩)
  have hs := sum_le_sum (s := univ) fun i _ => h (w i)
  rw [packet_total hw hA,← mul_sum,sum_comm] at hs
  have ht : (∑ k ∈ I, ∑ i, ‖packet (B k) g (w i)‖^2) =
      (Fintype.card ι:ℝ) * ∑ k ∈ I, energy (B k) g := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => packet_total hw (hB k hk)
  rw [ht,mul_left_comm C] at hs
  exact le_of_mul_le_mul_left hs (Nat.cast_pos.mpr Fintype.card_pos)

end Moment

#print axioms Moment.energy_nonneg
#print axioms Moment.packet_norm
#print axioms Moment.packet_total
#print axioms Moment.packet_compare
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α β : Type} {d s : ℕ}

def box (s : ℕ) (A : Finset α) : Finset (Fin s → α) :=
  Fintype.piFinset fun _ : Fin s => A

theorem mem_box {x : Fin s → α} {A : Finset α} : x ∈ box s A ↔ ∀ i, x i ∈ A :=
  Fintype.mem_piFinset

theorem card_box (A : Finset α) (s : ℕ) : (box s A).card = A.card^s :=
  Fintype.card_piFinset_const A s

def many (f : α → Vec d) (x : Fin s → α) : Vec d := ∑ i, f (x i)

def pair (g : β → Vec d) (f : α → Vec d) (x : β × α) : Vec d := g x.1 + f x.2

theorem packet_box (A : Finset α) (s : ℕ) (f : α → Vec d) (w : Param d) :
    packet (box s A) (many f) w = (packet A f w)^s := by
  simp only [packet,box,many,wave_block,Finset.sum_pow']

theorem packet_pair (B : Finset β) (A : Finset α) (g : β → Vec d) (f : α → Vec d)
    (w : Param d) : packet (B ×ˢ A) (pair g f) w = packet B g w * packet A f w := by
  unfold packet
  rw [sum_product,sum_mul]
  simp only [pair,wave_add,mul_sum]

def slice (A : Finset α) (r : α → ℕ) (a : ℕ) := A.filter fun x => r x = a

theorem slice_best (A : Finset α) {p : ℕ} (hp : 0 < p) (r : α → ℕ)
    (hr : ∀ x ∈ A, r x < p) (f : α → Vec d) (w : Param d) :
    ∃ a ∈ range p, ‖packet A f w‖ ≤ p * ‖packet (slice A r a) f w‖ := by
  have h : packet A f w = ∑ a ∈ range p, packet (slice A r a) f w := by
    unfold packet slice
    exact (sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr (hr x hx))
      (fun x => wave w (f x))).symm
  obtain ⟨a,ha,hmax⟩ := exists_max_image (range p) (fun j => ‖packet (slice A r j) f w‖)
    ⟨0,mem_range.mpr hp⟩
  refine ⟨a,ha,?_⟩
  rw [h]
  refine (norm_sum_le _ _).trans ((sum_le_sum hmax).trans ?_)
  simp

theorem energy_slice (B : Finset β) (A : Finset α) (g : β → Vec d)
    (f : α → Vec d) (s : ℕ) {p : ℕ} (hp : 0 < p) (r : α → ℕ)
    (hr : ∀ x ∈ A, r x < p) :
    energy (B ×ˢ box s A) (pair g (many f)) ≤
      (p:ℝ)^(2*s) * ∑ a ∈ range p, energy (B ×ˢ box s (slice A r a)) (pair g (many f)) := by
  refine packet_compare _ _ _ (fun a => B ×ˢ box s (slice A r a)) _ _ ?_
  intro w
  obtain ⟨a,ha,ht⟩ := slice_best A hp r hr f w
  have h1 := single_le_sum (f := fun j => ‖packet (B ×ˢ box s (slice A r j))
    (pair g (many f)) w‖^2) (fun _ _ => sq_nonneg _) ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ p^(2*s)))
  simp only [packet_pair,packet_box,norm_mul,norm_pow]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ht s
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (packet B g w))
  refine (pow_le_pow_left₀ (by positivity) h3 2).trans ?_
  rw [mul_pow (p:ℝ) _ s, Nat.mul_comm 2 s, pow_mul (p:ℝ)]
  exact le_of_eq (by ring)

end Moment

#print axioms Moment.packet_box
#print axioms Moment.packet_pair
#print axioms Moment.slice_best
#print axioms Moment.energy_slice
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α β : Type} {d : ℕ}

def pairCount (A : Finset α) (f : α → Vec d) (B : Finset β) (g : β → Vec d) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, if f x = g y then (1:ℝ) else 0

def hits (A : Finset α) (f : α → Vec d) (z : Vec d) : ℝ :=
  ∑ x ∈ A, if f x = z then (1:ℝ) else 0

theorem matches_sum (A : Finset α) (f : α → Vec d) (B : Finset β) (g : β → Vec d)
    {S : Finset (Vec d)} (hA : ∀ x ∈ A, f x ∈ S) :
    pairCount A f B g = ∑ z ∈ S, hits A f z * hits B g z := by
  unfold pairCount hits
  simp only [sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem (f x) (hA x hx)]
  · rw [if_pos rfl,one_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases hh : g y = f x
    · rw [if_pos hh,if_pos hh.symm]
    · rw [if_neg hh,if_neg (Ne.symm hh)]
  · intro z _ hz
    rw [if_neg (Ne.symm hz),zero_mul]

theorem matches_le (A : Finset α) (f : α → Vec d) (B : Finset β) (g : β → Vec d) :
    pairCount A f B g ≤ (energy A f + energy B g)/2 := by
  let S := A.image f ∪ B.image g
  have hA : ∀ x ∈ A, f x ∈ S := fun _ hx => mem_union_left _ (mem_image_of_mem f hx)
  have hB : ∀ x ∈ B, g x ∈ S := fun _ hx => mem_union_right _ (mem_image_of_mem g hx)
  change pairCount A f B g ≤ (pairCount A f A f + pairCount B g B g)/2
  rw [matches_sum _ _ _ _ hA,matches_sum A f A f hA,matches_sum B g B g hB,
    ← sum_add_distrib,sum_div]
  exact sum_le_sum fun z _ => by nlinarith [sq_nonneg (hits A f z - hits B g z)]

theorem energy_translate (A : Finset α) (f : α → Vec d) (b : Vec d) :
    energy A (fun x => b + f x) = energy A f := by
  simp only [energy,add_right_inj]

theorem energy_bound (A : Finset α) (f : α → Vec d) :
    energy A f ≤ (A.card:ℝ)^2 := by
  have h : energy A f ≤ ∑ _x ∈ A, ∑ _y ∈ A, (1:ℝ) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> norm_num
  simpa [sq] using h

theorem energy_map (A : Finset α) (f : α → Vec d) (B : Finset β) (g : β → Vec d)
    (e : α → β) (he : Set.InjOn e ↑A) (hm : ∀ x ∈ A, e x ∈ B)
    (h : ∀ x ∈ A, ∀ y ∈ A, f x = f y → g (e x) = g (e y)) :
    energy A f ≤ energy B g := by
  classical
  have hS : A.image e ⊆ B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hm x hx
  have hab : energy A f ≤ energy (A.image e) g := by
    unfold energy
    conv_rhs => rw [sum_image he]
    refine sum_le_sum fun x hx => ?_
    rw [sum_image he]
    refine sum_le_sum fun y hy => ?_
    by_cases hh : f x = f y
    · rw [if_pos hh,if_pos (h x hx y hy hh)]
    · rw [if_neg hh]
      split <;> norm_num
  refine hab.trans ?_
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ =>
    sum_nonneg fun _ _ => by split <;> norm_num))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by split <;> norm_num)

end Moment

#print axioms Moment.matches_sum
#print axioms Moment.matches_le
#print axioms Moment.energy_bound
#print axioms Moment.energy_map
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α β : Type} {d : ℕ}

theorem sum_cover (A : Finset α) (I : Finset β) (B : β → Finset α)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ B i)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A, f x ≤ ∑ i ∈ I, ∑ x ∈ B i, f x := by
  classical
  have h : ∑ x ∈ A, f x ≤ ∑ x ∈ A, ∑ i ∈ I, if x ∈ B i then f x else 0 := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨i,hi,hi'⟩ := hc x hx
    have ht := single_le_sum (f := fun j => if x ∈ B j then f x else 0)
      (fun _ _ => by split; exact hf x; exact le_rfl) hi
    rwa [if_pos hi'] at ht
  rw [sum_comm (s := A)] at h
  refine h.trans (sum_le_sum fun i _ => ?_)
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ => hf _)

theorem energy_cover (A : Finset α) (I : Finset β) (B : β → Finset α)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ B i) (f : α → Vec d) :
    energy A f ≤ (I.card:ℝ) * ∑ i ∈ I, energy (B i) f := by
  classical
  have h1 : energy A f ≤ ∑ i ∈ I, ∑ j ∈ I, pairCount (B i) f (B j) f := by
    unfold energy
    refine (sum_cover A I B hc _ (fun _ => sum_nonneg fun _ _ => by
      split <;> norm_num)).trans (sum_le_sum fun i _ => ?_)
    unfold pairCount
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun x _ => sum_cover A I B hc _ (fun _ => by split <;> norm_num)
  have h2 := sum_le_sum (s := I) fun i _ =>
    sum_le_sum (s := I) fun j _ => matches_le (B i) f (B j) f
  refine h1.trans (h2.trans ?_)
  simp only [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

theorem prefix_bound (B : Finset β) (A : Finset α)
    (g : β → Vec d) (f : α → Vec d) (K : ℕ)
    (hc : ∀ x ∈ B, (B.filter fun y =>
      ∃ a ∈ A, ∃ b ∈ A, g x + f a = g y + f b).card ≤ K) :
    energy (B ×ˢ A) (pair g f) ≤ (B.card:ℝ) * K * energy A f := by
  classical
  have h1 : energy (B ×ˢ A) (pair g f) = ∑ x ∈ B, ∑ y ∈ B,
      pairCount A (fun a => g x + f a) A (fun b => g y + f b) := by
    simp only [energy,pair,sum_product,pairCount]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h1,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  let C := B.filter fun y => ∃ a ∈ A, ∃ b ∈ A, g x + f a = g y + f b
  have he : (C.card:ℝ) ≤ K := by exact_mod_cast hc x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (energy_nonneg A f))
  rw [← nsmul_eq_mul,← sum_const]
  unfold C
  rw [sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · have hh := matches_le A (fun a => g x + f a) A (fun b => g y + f b)
    rw [energy_translate,energy_translate] at hh
    linarith
  · rename_i hn
    push Not at hn
    refine sum_nonpos fun a ha => sum_nonpos fun b hb => ?_
    rw [if_neg (hn a ha b hb)]

end Moment

#print axioms Moment.sum_cover
#print axioms Moment.energy_cover
#print axioms Moment.prefix_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s t : ℕ}

def node (d n : ℕ) : Vec d := fun i => (n:ℤ)^(i.val+1)

def power (x : Fin t → ℕ) (r : ℤ) (k : ℕ) : ℤ :=
  ∑ i, ((x i:ℤ) - r)^k

def J (d t X : ℕ) := energy (box t (range X)) (many (node d))

theorem power_node (x : Fin t → ℕ) (i : Fin d) :
    many (node d) x i = power x 0 (i.val+1) := by
  simp [many,node,power,Finset.sum_apply]

theorem power_zero (x : Fin t → ℕ) (r : ℤ) : power x r 0 = t := by
  simp [power]

theorem power_shift (x : Fin t → ℕ) (r : ℤ) (k : ℕ) :
    power x r k = ∑ j ∈ range (k+1), power x 0 j * (-r)^(k-j) * k.choose j := by
  unfold power
  simp only [sub_zero]
  simp only [sub_eq_add_neg,add_pow]
  rw [sum_comm]
  simp only [sum_mul]

theorem shift_equal {x y : Fin t → ℕ}
    (he : many (node d) x = many (node d) y)
    (r : ℤ) (k : ℕ) (hk : k ≤ d) : power x r k = power y r k := by
  rw [power_shift x r k,power_shift y r k]
  refine sum_congr rfl fun j hj => ?_
  have h : power x 0 j = power y 0 j := by
    cases j with
    | zero => rw [power_zero,power_zero]
    | succ j =>
      let i : Fin d := ⟨j,by have := mem_range.mp hj; omega⟩
      exact (power_node x i).symm.trans ((congrFun he i).trans (power_node y i))
  rw [h]

theorem shift_pairs {x y : Fin t → ℕ} {a b : Fin s → ℕ}
    (he : many (node d) x + many (node d) a = many (node d) y + many (node d) b)
    (r : ℤ) (k : ℕ) (hk : k ≤ d) :
    power x r k + power a r k = power y r k + power b r k := by
  rw [power_shift x r k,power_shift a r k,power_shift y r k,power_shift b r k,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h : power x 0 j + power a 0 j = power y 0 j + power b 0 j := by
    cases j with
    | zero => simp only [power_zero]
    | succ j =>
      let i : Fin d := ⟨j,by have := mem_range.mp hj; omega⟩
      have h' := congrFun he i
      simp only [Pi.add_apply,power_node] at h'
      exact h'
  rw [← add_mul,← add_mul,← add_mul,← add_mul,h]

theorem power_step {x : Fin t → ℕ} {p r : ℕ} (hr : ∀ i, x i % p = r) (k : ℕ) :
    power x r k = (p:ℤ)^k * power (fun i => x i / p) 0 k := by
  unfold power
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (x i:ℤ) - r = p * ((x i / p : ℕ):ℤ) := by
    have h' := Nat.mod_add_div (x i) p
    rw [hr] at h'
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm];exact_mod_cast h'.symm)
  rw [h,mul_pow,sub_zero]

theorem inner_congruence {x y : Fin t → ℕ} {a b : Fin s → ℕ} {p r : ℕ}
    (ha : ∀ i, a i % p = r) (hb : ∀ i, b i % p = r)
    (he : many (node d) x + many (node d) a = many (node d) y + many (node d) b)
    (k : ℕ) (hk : k ≤ d) :
    (p:ℤ)^k ∣ power y r k - power x r k := by
  have ht := shift_pairs he r k hk
  rw [power_step ha,power_step hb] at ht
  exact ⟨power (fun i => a i / p) 0 k - power (fun i => b i / p) 0 k,
    by rw [mul_sub]; linarith⟩

end Moment

#print axioms Moment.power_shift
#print axioms Moment.shift_equal
#print axioms Moment.shift_pairs
#print axioms Moment.power_step
#print axioms Moment.inner_congruence
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s X p r : ℕ}

def classBox (s X p r : ℕ) := box s (slice (range X) (fun n => n%p) r)

theorem class_mod {x : Fin s → ℕ} (hx : x ∈ classBox s X p r) :
    ∀ i, x i % p = r := fun i => (mem_filter.mp (mem_box.mp hx i)).2

theorem energy_inner (s X r d : ℕ) {p : ℕ} (hp : 0 < p) :
    energy (classBox s X p r) (many (node d)) ≤ J d s (X/p+1) := by
  let e : (Fin s → ℕ) → (Fin s → ℕ) := fun x i => x i / p
  refine energy_map _ _ (box s (range (X/p+1))) _ e ?_ ?_ ?_
  · intro x hx y hy he
    have h1 := class_mod hx
    have h2 := class_mod hy
    funext i
    have h3 := Nat.mod_add_div (x i) p
    have h4 := Nat.mod_add_div (y i) p
    have h5 : x i / p = y i / p := congrFun he i
    rw [h1,h5] at h3
    rw [h2] at h4
    exact h3.symm.trans h4
  · intro x hx
    exact mem_box.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp (mem_box.mp hx i)).1).le))
  · intro x hx y hy he
    funext i
    have h := shift_equal he r (i.val+1) i.isLt
    rw [power_step (class_mod hx),power_step (class_mod hy)] at h
    rw [power_node,power_node]
    exact mul_left_cancel₀ (by positivity : (p:ℤ)^(i.val+1) ≠ 0) h

def constrained (B : Finset (Fin d → ℕ)) (p r : ℕ) (x : Fin d → ℕ) :=
  B.filter fun y => ∀ i : Fin d,
    (p:ℤ)^(i.val+1) ∣ power y r (i.val+1) - power x r (i.val+1)

theorem energy_constrained {B : Finset (Fin d → ℕ)} (s X : ℕ)
    {p K : ℕ} (hp : 0 < p) (hc : ∀ r < p, ∀ x ∈ B, (constrained B p r x).card ≤ K) :
    energy (B ×ˢ box s (range X)) (pair (many (node d)) (many (node d))) ≤
      (p:ℝ)^(2*s+1) * ((B.card:ℝ) * K * J d s (X/p+1)) := by
  have h1 := energy_slice B (range X) (many (node d)) (node d) s hp
    (fun n => n%p) (fun n _ => Nat.mod_lt n hp)
  have h2 (r : ℕ) (hr : r ∈ range p) :
      energy (B ×ˢ classBox s X p r) (pair (many (node d)) (many (node d))) ≤
        (B.card:ℝ) * K * J d s (X/p+1) := by
    refine (prefix_bound B (classBox s X p r) (many (node d)) (many (node d)) K ?_).trans
      (mul_le_mul_of_nonneg_left (energy_inner s X r d hp) (by positivity))
    intro x hx
    refine le_trans (card_le_card ?_) (hc r (mem_range.mp hr) x hx)
    intro y hy
    obtain ⟨hy',a,ha,b,hb,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',fun i =>
      inner_congruence (class_mod ha) (class_mod hb) he (i.val+1) i.isLt⟩
  refine h1.trans ((mul_le_mul_of_nonneg_left (sum_le_sum h2)
    (by positivity : (0:ℝ) ≤ p^(2*s))).trans ?_)
  simp only [sum_const,card_range,nsmul_eq_mul,pow_succ,mul_assoc,le_refl]

end Moment

#print axioms Moment.energy_inner
#print axioms Moment.energy_constrained
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {p d w : ℕ}

theorem pow_linear (b q v : ℤ) (n : ℕ) :
    q^2 ∣ (b+q*v)^(n+1)-b^(n+1)-q*((n+1:ℕ):ℤ)*v*b^n := by
  induction n with
  | zero => exact ⟨0,by norm_num⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    have he : (b+q*v)^(n+1) =
        b^(n+1)+q*((n+1:ℕ):ℤ)*v*b^n+q^2*c := by linarith
    refine ⟨c*(b+q*v)+((n+1:ℕ):ℤ)*v^2*b^n,?_⟩
    rw [pow_succ (b+q*v) (n+1),pow_succ b (n+1),he,pow_succ b n]
    push_cast
    ring

theorem linearized {q : ℤ} (x y : Fin d → ℕ) (v : Fin d → ℤ) (r : ℤ) (n : ℕ)
    (h : ∀ i, (y i:ℤ) - x i = q * v i) :
    q^2 ∣ power y r (n+1)-power x r (n+1)-
      q*((n+1:ℕ):ℤ)*(∑ i, v i*((x i:ℤ)-r)^n) := by
  unfold power
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [show (y i:ℤ)-r=(x i:ℤ)-r+q*v i by linarith [h i],← mul_assoc]
  exact pow_linear _ _ _ _

theorem first_order {x y : Fin d → ℕ} (v : Fin d → ℤ) (r : ℤ)
    [Fact p.Prime] (hp : 0 < p) (hw : 0 < w) (h : ∀ i, (y i:ℤ)-x i = (p:ℤ)^w*v i)
    (n : ℕ) (hn : n+1 < p)
    (he : (p:ℤ)^(w+1) ∣ power y r (n+1) - power x r (n+1)) :
    (∑ i, (v i : ZMod p)*((x i:ZMod p)-(r:ZMod p))^n) = 0 := by
  have h2 : (p:ℤ)^(w+1) ∣ ((p:ℤ)^w)^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have h3 := h2.trans (linearized x y v r n h)
  have h4 := dvd_sub he h3
  rw [sub_sub_cancel,pow_succ,mul_assoc] at h4
  have h5 := (mul_dvd_mul_iff_left (by positivity : (p:ℤ)^w ≠ 0)).mp h4
  have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h5
  push_cast at h6
  have hn' : ((n+1:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hn.not_ge (Nat.le_of_dvd (by omega) h)
  push_cast at hn'
  exact (mul_eq_zero.mp h6).resolve_left hn'

end Moment

#print axioms Moment.pow_linear
#print axioms Moment.linearized
#print axioms Moment.first_order
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {p d X : ℕ} {x y : Fin d → ℕ}

def separated (p : ℕ) (x : Fin d → ℕ) := Function.Injective (fun i => x i % p)

theorem coordinate_step (hp : p.Prime) (hd : d < p) (hx : separated p x)
    (r : ℤ) {w : ℕ} (hw : 0 < w)
    (h : ∀ i, (p:ℤ)^w ∣ (y i:ℤ)-x i)
    (he : ∀ i : Fin d, (p:ℤ)^(w+1) ∣ power y r (i.val+1) - power x r (i.val+1)) :
    ∀ i, (p:ℤ)^(w+1) ∣ (y i:ℤ)-x i := by
  let : Fact p.Prime := ⟨hp⟩
  choose v hv using h
  let f : Fin d → ZMod p := fun i => (x i : ZMod p) - (r : ZMod p)
  have hf : Function.Injective f := by
    intro i j hij
    exact hx ((ZMod.natCast_eq_natCast_iff' _ _ p).mp (sub_left_inj.mp hij))
  have h0 : (fun i => (v i:ZMod p)) = (0 : Fin d → ZMod p) := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf fun i => ?_
    exact first_order v r hp.pos hw hv i.val (lt_of_le_of_lt i.isLt hd) (he i)
  intro i
  have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) p).mp (congrFun h0 i)
  rw [hv,pow_succ]
  exact mul_dvd_mul_left _ hi

theorem unique_lift (hp : p.Prime) (hd : d < p) (hx : separated p x)
    (hX : X ≤ p^d) (h1 : x ∈ box d (range X)) (h2 : y ∈ box d (range X))
    (r : ℤ) (h0 : ∀ i, x i % p = y i % p)
    (he : ∀ i : Fin d, (p:ℤ)^d ∣ power y r (i.val+1) - power x r (i.val+1)) :
    x = y := by
  have step : ∀ w : ℕ, w ≤ d → ∀ i, (p:ℤ)^w ∣ (y i:ℤ)-x i := by
    intro w
    induction w with
    | zero => simp
    | succ w ih =>
      intro hw
      by_cases hz : w = 0
      · subst w
        intro i
        rw [pow_one]
        exact (Nat.modEq_iff_dvd (n := p) (a := x i) (b := y i)).mp (h0 i)
      exact coordinate_step hp hd hx r (Nat.pos_of_ne_zero hz) (ih (by omega))
        (fun i => (pow_dvd_pow (p:ℤ) hw).trans (he i))
  funext i
  have hm : x i % (p^d) = y i % (p^d) := by
    change Nat.ModEq (p^d) (x i) (y i)
    rw [Nat.modEq_iff_dvd,Nat.cast_pow]
    exact step d le_rfl i
  rwa [Nat.mod_eq_of_lt ((mem_range.mp (mem_box.mp h1 i)).trans_le hX),
    Nat.mod_eq_of_lt ((mem_range.mp (mem_box.mp h2 i)).trans_le hX)] at hm

end Moment

#print axioms Moment.coordinate_step
#print axioms Moment.unique_lift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {p d r X : ℕ}

abbrev liftCode (p d : ℕ) := ∀ i : Fin d, ZMod p × ZMod (p^(d-(i.val+1)))

def record (p r : ℕ) (x y : Fin d → ℕ) (i : Fin d) : ℤ :=
  (power y r (i.val+1) - power x r (i.val+1))/(p:ℤ)^(i.val+1)

def pack (p r : ℕ) (x y : Fin d → ℕ) : liftCode p d :=
  fun i => (y i,record p r x y i)

theorem record_unique {a b c : ℤ} {k : ℕ} (hk : k ≤ d)
    (ha : (p:ℤ)^k ∣ a-c) (hb : (p:ℤ)^k ∣ b-c)
    (he : (((a-c)/(p:ℤ)^k:ℤ) : ZMod (p^(d-k))) = (((b-c)/(p:ℤ)^k:ℤ) : ZMod (p^(d-k)))) :
    (p:ℤ)^d ∣ b-a := by
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  rw [Nat.cast_pow] at h
  have hh := mul_dvd_mul_left ((p:ℤ)^k) h
  rwa [← pow_add,Nat.add_sub_of_le hk,mul_sub,Int.mul_ediv_cancel_of_dvd hb,
    Int.mul_ediv_cancel_of_dvd ha,sub_sub_sub_cancel_right] at hh

theorem pack_inj {B : Finset (Fin d → ℕ)} (hp : p.Prime) (hd : d < p)
    (hX : X ≤ p^d) (hB : B ⊆ box d (range X)) (hs : ∀ y ∈ B, separated p y)
    (x : Fin d → ℕ) (r : ℕ) : Set.InjOn (pack p r x) ↑(constrained B p r x) := by
  intro y hy z hz he
  obtain ⟨hy',ha⟩ := mem_filter.mp hy
  obtain ⟨hz',hb⟩ := mem_filter.mp hz
  refine unique_lift hp hd (hs y hy') hX (hB hy') (hB hz') r ?_ ?_
  · intro i
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (congrArg Prod.fst (congrFun he i))
  · intro i
    exact record_unique i.isLt (ha i) (hb i) (congrArg Prod.snd (congrFun he i))

def diag (d : ℕ) := d + d*(d-1)/2

theorem code_size [NeZero p] (d : ℕ) :
    Fintype.card (∀ i : Fin d, ZMod p × ZMod (p^(d-(i.val+1)))) = p^diag d := by
  have he : (∑ i : Fin d, (d-(i.val+1))) = d*(d-1)/2 := by
    calc
      _ = ∑ i : Fin d, i.val := Equiv.sum_comp Fin.revPerm (fun i : Fin d => i.val)
      _ = _ := by simpa [Finset.sum_range_id] using Fin.sum_univ_eq_sum_range (fun i => i) d
  rw [Fintype.card_pi]
  simp only [Fintype.card_prod,ZMod.card,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,prod_pow_eq_pow_sum,he,diag,pow_add]

theorem constraints_card {B : Finset (Fin d → ℕ)} (hp : p.Prime) (hd : d < p)
    (hX : X ≤ p^d) (hB : B ⊆ box d (range X)) (hs : ∀ y ∈ B, separated p y)
    (x : Fin d → ℕ) (r : ℕ) : (constrained B p r x).card ≤ p^diag d := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hin := pack_inj hp hd hX hB hs x r
  rw [← card_image_of_injOn hin]
  rw [← code_size]
  exact card_le_univ _

end Moment

#print axioms Moment.record_unique
#print axioms Moment.pack_inj
#print axioms Moment.code_size
#print axioms Moment.constraints_card
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s t p X : ℕ}

def colors (p : ℕ) (x : Fin t → ℕ) := univ.image fun i => x i % p

def front (d s : ℕ) (π : Equiv.Perm (Fin (d+s))) (x : Fin (d+s) → ℕ) :
    Fin d → ℕ := fun i => x (π (Fin.castAdd s i))

def back (d s : ℕ) (π : Equiv.Perm (Fin (d+s))) (x : Fin (d+s) → ℕ) :
    Fin s → ℕ := fun i => x (π (Fin.natAdd d i))

def splitTuple (d s : ℕ) (π : Equiv.Perm (Fin (d+s))) (x : Fin (d+s) → ℕ) :=
  (front d s π x, back d s π x)

theorem permute_front {x : Fin (d+s) → ℕ} (h : d ≤ (colors p x).card) :
    ∃ π : Equiv.Perm (Fin (d+s)), separated p (front d s π x) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (colors p x) by simpa using h)
  have hex (i : Fin d) : ∃ j, x j % p = (e i).val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (e i).property
    exact ⟨j,hj⟩
  choose g hg using hex
  have hi : Function.Injective g := by
    intro i j he
    apply e.injective
    exact Subtype.ext (by rw [← hg i,← hg j,he])
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd s) g
    (fun i j h => Fin.ext (congrArg (fun u : Fin (d+s) => u.val) h)) hi
  refine ⟨π,?_⟩
  intro i j he
  simp only [front,hπ,hg] at he
  exact e.injective (Subtype.ext he)

theorem split_injective (d s : ℕ) (π : Equiv.Perm (Fin (d+s))) :
    Function.Injective (splitTuple d s π) := by
  intro x y h
  have h1 : front d s π x = front d s π y := congrArg Prod.fst h
  have h2 : back d s π x = back d s π y := congrArg Prod.snd h
  have h3 (z : Fin (d+s) → ℕ) :
      Fin.append (front d s π z) (back d s π z) = z ∘ π :=
    Fin.append_castAdd_natAdd (f := z ∘ π)
  have h4 : x ∘ π = y ∘ π := by rw [← h3,← h3 y,h1,h2]
  funext i
  obtain ⟨j,hj⟩ := π.surjective i
  rw [← hj]
  exact congrFun h4 j

theorem split_power (d s : ℕ) (π : Equiv.Perm (Fin (d+s))) (x : Fin (d+s) → ℕ) :
    pair (many (node d)) (many (node d)) (splitTuple d s π x) = many (node d) x := by
  have ht := Equiv.sum_comp π (fun i => node d (x i))
  rw [Fin.sum_univ_add] at ht
  exact ht

open scoped Classical

def selected (d X p : ℕ) :=
  (box d (range X)).filter fun x => separated p x

def permClass (d s X p : ℕ) (π : Equiv.Perm (Fin (d+s))) :=
  (box (d+s) (range X)).filter fun x => separated p (front d s π x)

theorem perm_bound (d s X p : ℕ) (π : Equiv.Perm (Fin (d+s))) :
    energy (permClass d s X p π) (many (node d)) ≤
      energy (selected d X p ×ˢ box s (range X)) (pair (many (node d)) (many (node d))) := by
  refine energy_map _ _ _ _ (splitTuple d s π) (split_injective d s π).injOn ?_ ?_
  · intro x hx
    obtain ⟨hb,hs⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_box.mpr fun _ => mem_box.mp hb _,hs⟩,
      mem_box.mpr fun _ => mem_box.mp hb _⟩
  · intro x _ y _ he
    rw [split_power,split_power,he]

end Moment

#print axioms Moment.permute_front
#print axioms Moment.split_injective
#print axioms Moment.split_power
#print axioms Moment.perm_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s t X p : ℕ}

theorem crt_eq (P : Finset ℕ) (hp : ∀ a ∈ P, Nat.Prime a) (hP : X ≤ ∏ a ∈ P, a)
    {x y : ℕ} (hx : x < X) (hy : y < X) (h : ∀ a ∈ P, x%a = y%a) : x = y := by
  have hs (u v : ℕ) (hv : v < X) (he : ∀ a ∈ P, u%a = v%a) : v ≤ u := by
    by_contra! hu
    have h1 := Finset.prod_primes_dvd (s := P) (v-u)
      (fun a ha => (hp a ha).prime)
      (fun a ha => Nat.ModEq.dvd' (show Nat.ModEq a u v from he a ha))
    have hh := hP.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hu) h1)
    omega
  exact le_antisymm (hs y x hx (fun a ha => (h a ha).symm)) (hs x y hy h)

abbrev Label (d t : ℕ) := (Fin d → ℕ) × (Fin t → Fin d)

def labels (d t X : ℕ) : Finset (Label d t) := box d (range X) ×ˢ univ

theorem label_exists {x : Fin t → ℕ} (hx : x ∈ box t (range X))
    (hX : 0 < X) (hc : (colors p x).card < d) :
    ∃ c ∈ labels d t X, ∀ i, x i % p = c.1 (c.2 i) % p := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (colors p x) ≤ Fintype.card (Fin d) by simpa using hc.le)
  let l : Fin t → Fin d := fun i => e ⟨x i%p,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have he (j : Fin d) : ∃ n ∈ range X, ∀ i, l i = j → x i % p = n % p := by
    by_cases hh : ∃ i, l i = j
    · obtain ⟨k,hk⟩ := hh
      refine ⟨x k,mem_box.mp hx k,fun i hi => ?_⟩
      have hh' : l i = l k := hi.trans hk.symm
      unfold l at hh'
      exact congrArg Subtype.val (e.injective hh')
    · exact ⟨0,mem_range.mpr hX,fun i hi => False.elim (hh ⟨i,hi⟩)⟩
  choose a ha ha' using he
  exact ⟨(a,l),mem_product.mpr ⟨mem_box.mpr ha,mem_univ _⟩,fun i => ha' _ i rfl⟩

open scoped Classical

def rare (d t X : ℕ) (P : Finset ℕ) :=
  (box t (range X)).filter fun x => ∀ p ∈ P, (colors p x).card < d

theorem code_rare (P : Finset ℕ) (hX : 0 < X) {x : Fin t → ℕ} (hx : x ∈ rare d t X P) :
    ∃ c ∈ Fintype.piFinset (fun _ : P => labels d t X),
      ∀ p : P, ∀ i, x i % p.val = (c p).1 ((c p).2 i) % p.val := by
  obtain ⟨hx',hh⟩ := mem_filter.mp hx
  choose f hf hg using fun p : P => label_exists hx' hX (hh p.val p.property)
  exact ⟨f,Fintype.mem_piFinset.mpr hf,hg⟩

theorem rare_card (P : Finset ℕ) (hp : ∀ a ∈ P, Nat.Prime a)
    (hP : X ≤ ∏ a ∈ P, a) (hX : 0 < X) (d t : ℕ) :
    (rare d t X P).card ≤ (X^d*d^t)^P.card := by
  choose c hc he using fun x : ↥(rare d t X P) => code_rare P hX x.property
  have hi : Function.Injective c := by
    intro x y h
    apply Subtype.ext
    funext i
    refine crt_eq P hp hP (mem_range.mp (mem_box.mp (mem_filter.mp x.property).1 i))
      (mem_range.mp (mem_box.mp (mem_filter.mp y.property).1 i)) ?_
    intro a ha
    have h1 := he x ⟨a,ha⟩ i
    rw [h] at h1
    exact h1.trans (he y ⟨a,ha⟩ i).symm
  let B := Fintype.piFinset (fun _ : P => labels d t X)
  have ht : B.card = (X^d*d^t)^P.card := by
    simp [B,labels,card_box]
  have hle : Fintype.card ↥(rare d t X P) ≤ Fintype.card ↥B :=
    Fintype.card_le_of_injective (fun x => (⟨c x,hc x⟩ : ↥B))
      (fun _ _ h => hi (congrArg Subtype.val h))
  simpa only [Fintype.card_coe,ht] using hle

end Moment

#print axioms Moment.crt_eq
#print axioms Moment.label_exists
#print axioms Moment.rare_card
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

open scoped Classical

abbrev Index (d s : ℕ) (P : Finset ℕ) :=
  Option (↥P × Equiv.Perm (Fin (d+s)))

def cluster (d s X : ℕ) (P : Finset ℕ) : Index d s P → Finset (Fin (d+s) → ℕ)
  | none => rare d (d+s) X P
  | some (p,π) => permClass d s X p.val π

theorem cluster_cover (d s X : ℕ) (P : Finset ℕ) :
    ∀ x ∈ box (d+s) (range X), ∃ i ∈ (univ : Finset (Index d s P)), x ∈ cluster d s X P i := by
  intro x hx
  by_cases h : ∀ p ∈ P, (colors p x).card < d
  · exact ⟨none,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
  push Not at h
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨π,hπ⟩ := permute_front he
  exact ⟨some (⟨p,hp⟩,π),mem_univ _,mem_filter.mpr ⟨hx,hπ⟩⟩

def multiplicity (d s : ℕ) : ℕ := d * (d+s).factorial + 1

theorem J_bound {P : Finset ℕ} {d s X : ℕ} (hc : P.card = d) {U : ℝ}
    (h : ∀ i, energy (cluster d s X P i) (many (node d)) ≤ U) :
    J d (d+s) X ≤ (multiplicity d s:ℝ)^2 * U := by
  have hn : (univ : Finset (Index d s P)).card = multiplicity d s := by
    simp [Index,multiplicity,Fintype.card_option,Fintype.card_perm,hc]
  have he := energy_cover _ _ _ (cluster_cover d s X P) (many (node d))
  rw [hn] at he
  refine he.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => h i)) (Nat.cast_nonneg _)).trans ?_)
  rw [sum_const,hn,nsmul_eq_mul,sq,mul_assoc]

theorem cluster_bound {d s p X : ℕ} (hp : p.Prime) (hd : d < p) (hX : X ≤ p^d)
    (π : Equiv.Perm (Fin (d+s))) :
    energy (permClass d s X p π) (many (node d)) ≤
      (p:ℝ)^(2*s+1) * (((X:ℝ)^d) * p^(diag d) * J d s (X/p+1)) := by
  have hs : selected d X p ⊆ box d (range X) := filter_subset _ _
  have ht (x : Fin d → ℕ) (hx : x ∈ selected d X p) : separated p x := (mem_filter.mp hx).2
  have he : ((selected d X p).card:ℝ) ≤ (X:ℝ)^d := by
    have hc := card_le_card hs
    rw [card_box,card_range] at hc
    exact_mod_cast hc
  have hj : 0 ≤ J d s (X/p+1) := energy_nonneg _ _
  refine (perm_bound d s X p π).trans ?_
  refine (energy_constrained s X hp.pos (fun r _ x _ => constraints_card hp hd hX hs ht x r)).trans ?_
  rw [Nat.cast_pow]
  gcongr

theorem rare_bound {P : Finset ℕ} {d s X : ℕ} (hp : ∀ a ∈ P, Nat.Prime a)
    (hc : P.card = d) (hP : X ≤ ∏ p ∈ P, p) (hX : 0 < X) :
    energy (rare d (d+s) X P) (many (node d)) ≤
      (((X:ℝ)^d * (d:ℝ)^(d+s))^d)^2 := by
  have hb := rare_card P hp hP hX d (d+s)
  rw [hc] at hb
  refine (energy_bound _ _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2)
  exact_mod_cast hb

end Moment

#print axioms Moment.cluster_cover
#print axioms Moment.J_bound
#print axioms Moment.cluster_bound
#print axioms Moment.rare_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

theorem prime_ladder (n B : ℕ) (hb : 0 < B) :
    ∃ P : Finset ℕ, P.card = n ∧ ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ p ≤ 2^n * B := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨P,hc,hP⟩ := ih
    obtain ⟨p,hp,hp',hp''⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n*B) (by positivity)
    have hB : B ≤ 2^n * B := Nat.le_mul_of_pos_left _ (by positivity)
    have h1 : 2^(n+1)*B = 2*(2^n*B) := by rw [pow_succ',mul_assoc]
    have hn : p ∉ P := fun h => hp'.not_ge (hP p h).2.2
    refine ⟨insert p P,by rw [card_insert_of_notMem hn,hc],?_⟩
    intro q hq
    rw [h1]
    rcases mem_insert.mp hq with rfl|h
    · exact ⟨hp,hB.trans_lt hp',hp''⟩
    obtain ⟨hq1,hq2,hq3⟩ := hP q h
    exact ⟨hq1,hq2,by omega⟩

theorem root_scale {d X : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X) :
    ∃ Y : ℕ, 1 ≤ Y ∧ Y^d ≤ X ∧ X < (2*Y)^d := by
  have hh : 1 < (2:ℕ)^d := Nat.one_lt_two_pow (by omega)
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near hX hh
  refine ⟨2^n,one_le_pow₀ (by decide),?_,?_⟩
  · rwa [← pow_mul,Nat.mul_comm n d,pow_mul]
  · rw [← pow_succ',← pow_mul,Nat.mul_comm (n+1) d,pow_mul]
    exact h2

theorem scale_primes {d X : ℕ} (hd : 3 ≤ d) (hX : (2*(d+4))^d ≤ X) :
    ∃ (Y : ℕ) (P : Finset ℕ), 1 ≤ Y ∧ Y^d ≤ X ∧ P.card = d ∧
      X ≤ (∏ a ∈ P, a) ∧ ∀ p ∈ P, Nat.Prime p ∧ d < p ∧ X ≤ p^d ∧
        p ≤ 2^(d+1)*Y ∧ p ≤ X := by
  have hx : 1 ≤ X := le_trans (one_le_pow₀ (by omega)) hX
  obtain ⟨Y,hy,h1,h2⟩ := root_scale (by omega : 1 ≤ d) hx
  have hy' : d+4 ≤ Y := by
    by_contra! hl
    exact h2.not_ge ((Nat.pow_le_pow_left (by omega : 2*Y ≤ 2*(d+4)) d).trans hX)
  obtain ⟨P,hc,hP⟩ := prime_ladder d (2*Y) (by omega)
  have hu : 2^(d+1)*Y ≤ X := by
    have h3 : 2^(d+1) ≤ Y^(d-1) := by
      calc
        _ ≤ (2:ℕ)^(2*(d-1)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 4^(d-1) := by rw [pow_mul];norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    refine le_trans (Nat.mul_le_mul_right _ h3) ?_
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact h1
  refine ⟨Y,P,hy,h1,hc,?_,?_⟩
  · have h3 : (∏ _a ∈ P, 2*Y) ≤ ∏ a ∈ P, a :=
      prod_le_prod (by intros; omega) (fun a ha => (hP a ha).2.1.le)
    rw [prod_const,hc] at h3
    exact h2.le.trans h3
  intro p hp
  obtain ⟨ha,hb,hh⟩ := hP p hp
  have h3 : p ≤ 2^(d+1)*Y := by rw [pow_succ,mul_assoc];exact hh
  exact ⟨ha,by omega,h2.le.trans (Nat.pow_le_pow_left hb.le _),h3,h3.trans hu⟩

end Moment

#print axioms Moment.prime_ladder
#print axioms Moment.root_scale
#print axioms Moment.scale_primes
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s a u D : ℕ} {X Y H Z p K : ℝ}

theorem prime_loss (hH : 2 ≤ H) (hy : 1 ≤ Y) (hyX : Y^d ≤ X)
    (hp : 0 ≤ p) (hpY : p ≤ H^(d+1)*Y)
    (hl : D+1+a ≤ d*(d-u)) :
    p^(D+1+a) ≤ H^((d+1)*(D+1+a)) * X^(d-u) := by
  have hY : 0 < Y := by linarith
  have h0 : 0 < H := by linarith
  refine (pow_le_pow_left₀ hp hpY _).trans ?_
  rw [mul_pow,pow_mul H]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_right₀ hy hl).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hyX _

theorem cluster_scale (hH : 2 ≤ H) (hy : 1 ≤ Y) (hyX : Y^d ≤ X)
    (hp : 0 ≤ p) (hpY : p ≤ H^(d+1)*Y) (hZ : 0 ≤ Z) (hz : p*Z ≤ 2*X)
    (hK : 0 ≤ K) (ha : a ≤ 2*s) (hu : u ≤ d) (hl : D+1+a ≤ d*(d-u)) :
    p^(2*s+1) * (X^d * p^D * (K*Z^(2*s-a))) ≤
      K * H^((d+1)*(D+1+a)+(2*s-a)) * X^(2*(d+s)-(a+u)) := by
  have hY : 0 < Y := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hyX
  have h0 : 0 < H := by linarith
  have ht : p^(2*s+1) * p^D = p^(D+1+a)*p^(2*s-a) := by
    rw [← pow_add,← pow_add,show 2*s+1+D=D+1+a+(2*s-a) by omega]
  have hb := prime_loss hH hy hyX hp hpY hl
  have he := pow_le_pow_left₀ (mul_nonneg hp hZ)
    (hz.trans (mul_le_mul_of_nonneg_right hH hX.le)) (2*s-a)
  calc
    _ = K*X^d * (p^(2*s+1)*p^D) * Z^(2*s-a) := by ring
    _ = K*X^d * p^(D+1+a) * (p*Z)^(2*s-a) := by rw [ht,mul_pow];ring
    _ ≤ K*X^d * (H^((d+1)*(D+1+a))*X^(d-u)) * (H*X)^(2*s-a) := by gcongr
    _ = _ := by
      rw [show 2*(d+s)-(a+u) = d+(d-u)+(2*s-a) by omega,pow_add X,pow_add X,
        pow_add H _ (2*s-a),mul_pow]
      ring

theorem ceiling_scale (X p : ℕ) (hp : p ≤ X) :
    (p:ℝ)*((X/p+1:ℕ):ℝ) ≤ 2*(X:ℝ) := by
  have h : p*(X/p+1) ≤ 2*X := by
    rw [mul_add,mul_one]
    have hx := Nat.div_add_mod X p
    omega
  exact_mod_cast h

end Moment

#print axioms Moment.prime_loss
#print axioms Moment.cluster_scale
#print axioms Moment.ceiling_scale
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

def height (d : ℕ) := 2*(d+4)
def room (d : ℕ) := 1000000*d^3
def charge (d : ℕ) := (height d : ℝ)^room d
def stage (d ℓ : ℕ) := charge d ^ (2*ℓ+1)
def gain (d : ℕ) := d/100000
def last (d : ℕ) := 49998*d
def length (d ℓ : ℕ) := 2*d^2+ℓ*d

variable {d s ℓ : ℕ}

theorem height_two (d : ℕ) : 2 ≤ (height d:ℝ) := by
  exact_mod_cast (show 2 ≤ height d by unfold height;omega)

theorem charge_one (d : ℕ) : 1 ≤ charge d :=
  one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans (height_two d))

theorem stage_one (d ℓ : ℕ) : 1 ≤ stage d ℓ := one_le_pow₀ (charge_one _)

theorem stage_step (d ℓ : ℕ) : stage d (ℓ+1) = charge d * (charge d * stage d ℓ) := by
  unfold stage
  rw [show 2*(ℓ+1)+1 = (2*ℓ+1)+1+1 by omega,pow_succ',pow_succ' (charge d) (2*ℓ+1)]

theorem length_step (d ℓ : ℕ) : length d (ℓ+1) = d + length d ℓ := by
  unfold length
  ring

theorem length_size (hl : ℓ ≤ last d) :
    2*d^2 ≤ length d ℓ ∧ length d ℓ ≤ 50000*d^2 := by
  unfold length
  unfold last at hl
  constructor
  · omega
  nlinarith only [Nat.mul_le_mul_right d hl]

theorem gain_size (hl : ℓ ≤ last d) : ℓ*gain d ≤ d^2 := by
  have h1 : ℓ ≤ 100000*d := by unfold last at hl; omega
  have h2 : 100000 * gain d ≤ d := by unfold gain;omega
  nlinarith only [Nat.mul_le_mul_right (gain d) h1,Nat.mul_le_mul_left d h2]

theorem gain_room (hd : 200000 ≤ d) (hl : ℓ ≤ last d) :
    diag d+1+ℓ*gain d ≤ d*(d-gain d) := by
  have hg : 100000 * gain d ≤ d := by unfold gain;omega
  have hh : (ℓ+d)*gain d ≤ 49999*d*gain d :=
    Nat.mul_le_mul_right _ (by unfold last at hl;omega)
  have he : 2*diag d ≤ d^2+2*d := by
    have h1 : 2*(d*(d-1)/2) ≤ d*(d-1) := by omega
    unfold diag
    nlinarith only [h1,Nat.mul_le_mul_left d (Nat.sub_le d 1)]
  rw [Nat.mul_sub]
  have h2 := Nat.mul_le_mul_left d hd
  have h3 : diag d+1+ℓ*gain d+d*gain d ≤ d*d := by
    nlinarith only [Nat.mul_le_mul_left d hg,hh,he,h2,hd]
  omega

theorem last_gain (hd : 10000000000 ≤ d) :
    49997*d^2 ≤ 100000*(last d*gain d) := by
  have h : d ≤ 100000*gain d+100000 := by unfold gain; omega
  unfold last
  nlinarith only [Nat.mul_le_mul_left d h,Nat.mul_le_mul_left d hd]

end Moment

#print axioms Moment.charge_one
#print axioms Moment.stage_step
#print axioms Moment.length_size
#print axioms Moment.gain_size
#print axioms Moment.gain_room
#print axioms Moment.last_gain
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s a : ℕ}

theorem multiplicity_base (hd : 200000 ≤ d) (hs : s ≤ 50000*d^2) :
    multiplicity d s ≤ height d ^ (1+3*(d+s)+1) := by
  let t := d+s
  have hh : d ≤ height d := by unfold height;omega
  have h2 : 2 ≤ height d := by omega
  have ht : t ≤ height d ^ 3 := by
    have h0 : d ≤ d^2 := by nlinarith
    have h1 : 50001*d^2 ≤ d*d^2 := Nat.mul_le_mul_right _ (by omega)
    have h3 : t ≤ d^3 := by unfold t; nlinarith only [h0,h1,hs]
    exact h3.trans (Nat.pow_le_pow_left hh _)
  have hf : t.factorial ≤ height d ^ (3*t) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left ht _)
  have he : d*t.factorial ≤ height d ^ (1+3*t) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul hh hf
  have h0 : 1 ≤ height d ^ (1+3*t) := one_le_pow₀ (by omega)
  change d*t.factorial+1 ≤ height d ^ (1+3*t+1)
  rw [pow_succ]
  exact le_trans (by omega : d*t.factorial+1 ≤ height d^(1+3*t)*2)
    (Nat.mul_le_mul_left _ h2)

theorem power_charge {n : ℕ} (hn : n ≤ room d) :
    (height d:ℝ)^n ≤ charge d :=
  pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (height_two d)) hn

theorem multiplicity_charge (hd : 200000 ≤ d) (hs : s ≤ 50000*d^2) :
    (multiplicity d s:ℝ)^2 ≤ charge d := by
  have h1 : (multiplicity d s:ℝ) ≤ (height d:ℝ) ^ (1+3*(d+s)+1) := by
    exact_mod_cast multiplicity_base hd hs
  refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
  rw [← pow_mul]
  apply power_charge
  unfold room
  have h2 : d ≤ d^2 := by nlinarith
  have h3 : d^2 ≤ d^3 := pow_le_pow_right₀ (by omega) (by omega)
  omega

theorem rare_charge (hd : 200000 ≤ d) (hs : s ≤ 50000*d^2) :
    (((d:ℝ)^(d+s))^d)^2 ≤ charge d := by
  have ht : (d:ℝ) ≤ (height d:ℝ) := by
    exact_mod_cast (show d ≤ height d by unfold height; omega)
  rw [← pow_mul,← pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ht _).trans (power_charge ?_)
  unfold room
  have h2 : d ≤ d^2 := by nlinarith
  have h3 : d+s ≤ 50001*d^2 := by omega
  nlinarith only [Nat.mul_le_mul_right d h3,Nat.zero_le (d^3)]

theorem step_charge (hd : 200000 ≤ d) (hs : s ≤ 50000*d^2)
    (he : diag d+1+a ≤ d*(d-gain d)) :
    (height d:ℝ)^((d+1)*(diag d+1+a)+(2*s-a)) ≤ charge d := by
  apply power_charge
  unfold room
  have h1 := he.trans (Nat.mul_le_mul_left d (Nat.sub_le d (gain d)))
  have h2 := Nat.mul_le_mul_left (d+1) h1
  have h3 : d^2 ≤ d^3 := pow_le_pow_right₀ (by omega) (by omega)
  nlinarith only [h2,h3,hs,Nat.sub_le (2*s) a,Nat.zero_le (d^3)]

end Moment

#print axioms Moment.multiplicity_charge
#print axioms Moment.rare_charge
#print axioms Moment.step_charge
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s ℓ X : ℕ}

theorem J_trivial (d s X : ℕ) : J d s X ≤ (X:ℝ)^(2*s) := by
  unfold J
  refine (energy_bound _ _).trans ?_
  rw [card_box,card_range,Nat.cast_pow,← pow_mul,Nat.mul_comm s 2]

theorem J_small (ht : X ≤ height d ^ d)
    (hl : ℓ ≤ last d) (hs : d^2 ≤ s) :
    J d s X ≤ stage d ℓ * (X:ℝ)^(2*s-ℓ*gain d) := by
  have h1 := gain_size hl
  have hx : (X:ℝ) ≤ (height d:ℝ)^d := by exact_mod_cast ht
  have h2 : (X:ℝ)^(ℓ*gain d) ≤ stage d ℓ := by
    refine (pow_le_pow_left₀ (by positivity) hx _).trans ?_
    rw [← pow_mul]
    have hc : d*(ℓ*gain d) ≤ room d := by
      unfold room
      nlinarith only [Nat.mul_le_mul_left d h1, Nat.zero_le (d^3)]
    exact (power_charge hc).trans (le_self_pow₀ (charge_one _) (by omega))
  refine (J_trivial d s X).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (by positivity :
    (0:ℝ) ≤ (X:ℝ)^(2*s-ℓ*gain d)))
  rw [← pow_add,Nat.add_sub_of_le (by omega : ℓ*gain d ≤ 2*s)]

theorem rare_stage {P : Finset ℕ} (hd : 200000 ≤ d)
    (hX : 1 ≤ X) (hp : ∀ a ∈ P, Nat.Prime a) (hc : P.card = d) (hP : X ≤ ∏ a ∈ P, a)
    (hs : 2*d^2 ≤ s) (ht : s ≤ 50000*d^2) (hl : ℓ+1 ≤ last d) :
    energy (rare d (d+s) X P) (many (node d)) ≤
      charge d * stage d ℓ * (X:ℝ)^(2*(d+s)-(ℓ+1)*gain d) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have he : d*d*2 ≤ 2*(d+s)-(ℓ+1)*gain d := by
    have hh := gain_size hl
    rw [sq] at hh hs
    omega
  have hq := (rare_charge hd ht).trans (le_mul_of_one_le_right
    (zero_le_one.trans (charge_one _)) (stage_one d ℓ))
  refine (rare_bound hp hc hP hX).trans ?_
  rw [mul_pow,mul_pow,← pow_mul (X:ℝ),← pow_mul (X:ℝ),mul_comm]
  exact mul_le_mul hq (pow_le_pow_right₀ hx he) (by positivity)
    (mul_nonneg (zero_le_one.trans (charge_one _)) (zero_le_one.trans (stage_one _ _)))

theorem cluster_stage {p Y : ℕ} (hd : 200000 ≤ d)
    (hl : ℓ+1 ≤ last d) (hy : 1 ≤ Y) (hyX : Y^d ≤ X) (hp : p.Prime)
    (hdp : d < p) (hXp : X ≤ p^d) (hpy : p ≤ 2^(d+1)*Y) (hpx : p ≤ X)
    (hs : 2*d^2 ≤ s) (ht : s ≤ 50000*d^2)
    (hi : J d s (X/p+1) ≤ stage d ℓ * (((X/p+1:ℕ):ℝ)^(2*s-ℓ*gain d)))
    (π : Equiv.Perm (Fin (d+s))) :
    energy (permClass d s X p π) (many (node d)) ≤
      charge d * stage d ℓ * (X:ℝ)^(2*(d+s)-(ℓ+1)*gain d) := by
  have h0 : ℓ ≤ last d := by omega
  have ha : ℓ*gain d ≤ 2*s := by have := gain_size h0; omega
  have hu : gain d ≤ d := Nat.div_le_self _ _
  have h1 : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have h2 : (Y:ℝ)^d ≤ X := by exact_mod_cast hyX
  have h3 : (p:ℝ) ≤ (height d:ℝ)^(d+1)*Y := by
    have ht' : (2:ℕ) ≤ height d := by unfold height; omega
    exact_mod_cast hpy.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' _))
  have hK := zero_le_one.trans (stage_one d ℓ)
  have he := gain_room hd h0
  have hstep := cluster_scale (height_two d) h1 h2 (Nat.cast_nonneg p) h3
    (Nat.cast_nonneg (X/p+1)) (ceiling_scale X p hpx) hK ha hu he
  refine (cluster_bound hp hdp hXp π).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)) (hstep.trans ?_)
  rw [Nat.add_mul ℓ 1,one_mul,mul_comm (charge d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (step_charge hd ht he) hK) (by positivity)

end Moment

#print axioms Moment.J_trivial
#print axioms Moment.J_small
#print axioms Moment.rare_stage
#print axioms Moment.cluster_stage
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

theorem moment_stages {d : ℕ} (hd : 200000 ≤ d) (ℓ : ℕ) (hl : ℓ ≤ last d) (X : ℕ) :
    J d (length d ℓ) X ≤ stage d ℓ * (X:ℝ)^(2*length d ℓ-ℓ*gain d) := by
  induction ℓ generalizing X with
  | zero =>
    rw [zero_mul,Nat.sub_zero]
    exact (J_trivial _ _ _).trans (le_mul_of_one_le_left (by positivity) (stage_one _ _))
  | succ ℓ ih =>
    by_cases h : X ≤ height d ^ d
    · exact J_small h hl (by have := (length_size hl).1; omega)
    have hX : (2*(d+4))^d ≤ X := (lt_of_not_ge h).le
    obtain ⟨Y,P,hy,h1,hc,hP,hp⟩ := scale_primes (by omega : 3 ≤ d) hX
    have hp' : ∀ p ∈ P, Nat.Prime p := fun p hm => (hp p hm).1
    have hx : 1 ≤ X := (one_le_pow₀ hy).trans h1
    have h0 : ℓ ≤ last d := by omega
    obtain ⟨hs,ht⟩ := length_size h0
    have hu (i : Index d (length d ℓ) P) :
        energy (cluster d (length d ℓ) X P i) (many (node d)) ≤
          charge d * stage d ℓ * (X:ℝ)^(2*(d+length d ℓ)-(ℓ+1)*gain d) := by
      rcases i with _|⟨p,π⟩
      · exact rare_stage hd hx hp' hc hP hs ht hl
      · obtain ⟨ha,hb,he,hf,hg⟩ := hp p.val p.property
        exact cluster_stage hd hl hy h1 ha hb he hf hg hs ht (ih h0 _) π
    rw [length_step,stage_step]
    have h2 := zero_le_one.trans (charge_one d)
    have h3 := zero_le_one.trans (stage_one d ℓ)
    refine (J_bound hc hu).trans ?_
    rw [mul_assoc (charge d) (charge d * stage d ℓ)]
    exact mul_le_mul_of_nonneg_right (multiplicity_charge hd ht) (by positivity)

def order (d : ℕ) := length d (last d)
def saving (d : ℕ) := last d * gain d

theorem order_value (d : ℕ) : order d = 50000*d^2 := by
  unfold order length last
  ring

theorem moment_bound {d : ℕ} (hd : 10000000000 ≤ d) (X : ℕ) :
    J d (order d) X ≤ stage d (last d) * (X:ℝ)^(2*order d-saving d) ∧
    49997*d^2 ≤ 100000*saving d :=
  ⟨moment_stages (by omega : 200000 ≤ d) (last d) le_rfl X,last_gain hd⟩

#check moment_bound

end Moment

#print axioms Moment.moment_stages
#print axioms Moment.order_value
#print axioms Moment.moment_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α β : Type} {d s : ℕ}

theorem sum_power_bound (A : Finset α) (f : α → ℝ) (hf : ∀ i ∈ A, 0 ≤ f i)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ A, f i)^n ≤ (A.card:ℝ)^(n-1) * ∑ i ∈ A, (f i)^n := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg A (f:=f)
    (by exact_mod_cast hn : (1:ℝ) ≤ n) hf
  rw [show (n:ℝ)-1 = ((n-1:ℕ):ℝ) by rw [Nat.cast_sub hn,Nat.cast_one]] at h
  simpa only [Real.rpow_natCast] using h

def weigh (w : Param d) (x : Vec d) : Param d := fun i => w i * x i

def tuples (s : ℕ) (A : Finset α) := box s A ×ˢ box s A

def gapVec (f : α → Vec d) (x : (Fin s → α) × (Fin s → α)) : Vec d :=
  many f x.1 - many f x.2

theorem wave_swap (w : Param d) (x y : Vec d) :
    wave (weigh w x) y = wave (weigh w y) x := by
  have h : angle (weigh w x) y = angle (weigh w y) x :=
    sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [wave,wave,h]

theorem packet_even (A : Finset α) (f : α → Vec d) (w : Param d) (s : ℕ) :
    ‖packet A f w‖^(2*s) = ∑ x ∈ tuples s A, (wave w (gapVec f x)).re := by
  rw [Nat.mul_comm 2 s,pow_mul,← norm_pow,← packet_box,packet_norm]
  simp only [tuples,sum_product,gapVec]

theorem switch_sum (B : Finset β) (g : β → Vec d) (A : Finset α)
    (f : α → Vec d) (w : Param d) (s : ℕ) :
    ∑ b ∈ B, ‖packet A f (weigh w (g b))‖^(2*s) ≤
      ∑ x ∈ tuples s A, ‖packet B g (weigh w (gapVec f x))‖ := by
  simp only [packet_even]
  rw [sum_comm]
  refine sum_le_sum fun x _ => le_trans ?_ (Complex.re_le_norm _)
  simp only [packet,Complex.re_sum]
  exact le_of_eq (sum_congr rfl fun i _ => congrArg Complex.re (wave_swap _ _ _))

end Moment

#print axioms Moment.sum_power_bound
#print axioms Moment.packet_even
#print axioms Moment.switch_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α : Type} {d s : ℕ}

theorem gap_hits (A : Finset α) (f : α → Vec d) (s : ℕ) (z : Vec d) :
    hits (tuples s A) (gapVec f) z ≤ energy (box s A) (many f) := by
  have h := matches_le (box s A) (many f) (box s A) (fun y => z + many f y)
  rw [energy_translate,add_self_div_two] at h
  simpa only [hits,tuples,sum_product,gapVec,pairCount,sub_eq_iff_eq_add] using h

theorem gap_collect (A : Finset α) (f : α → Vec d) {B : Finset (Vec d)}
    (hb : ∀ x ∈ tuples s A, gapVec f x ∈ B)
    (g : Vec d → ℝ) (hg : ∀ z, 0 ≤ g z) :
    ∑ x ∈ tuples s A, g (gapVec f x) ≤ energy (box s A) (many f) * ∑ z ∈ B, g z := by
  have he : (∑ x ∈ tuples s A, g (gapVec f x)) =
      ∑ z ∈ B, hits (tuples s A) (gapVec f) z * g z := by
    simp only [hits,sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_eq_single_of_mem (gapVec f x) (hb x hx)]
    · rw [if_pos rfl,one_mul]
    · intro y _ hy
      rw [if_neg (Ne.symm hy),zero_mul]
  rw [he,mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (gap_hits A f s z) (hg z)

theorem box_total (A : Finset α) (f : α → Vec d) {B : Finset (Vec d)}
    (hb : ∀ x ∈ tuples s A, gapVec f x ∈ B) (w : Param d) :
    ∑ z ∈ B, ‖packet A f (weigh w z)‖^(2*s) ≤
      energy (box s A) (many f) * ∑ z ∈ B, ‖packet B id (weigh w z)‖ := by
  exact (switch_sum B id A f w s).trans
    (gap_collect A f hb (fun z => ‖packet B id (weigh w z)‖) (fun _ => norm_nonneg _))

theorem gap_moment (A : Finset α) (f : α → Vec d) {B : Finset (Vec d)}
    (hb : ∀ x ∈ tuples s A, gapVec f x ∈ B) (w : Param d) :
    ∑ x ∈ tuples s A, ‖packet A f (weigh w (gapVec f x))‖^(2*s) ≤
       energy (box s A) (many f)^2 * ∑ z ∈ B, ‖packet B id (weigh w z)‖ := by
  have ht := gap_collect A f hb (fun z => ‖packet A f (weigh w z)‖^(2*s)) (by
    intro z
    exact pow_nonneg (norm_nonneg _) _)
  rw [sq,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (box_total A f hb w) (energy_nonneg _ _))

end Moment

#print axioms Moment.gap_hits
#print axioms Moment.gap_collect
#print axioms Moment.box_total
#print axioms Moment.gap_moment
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {α : Type} {d s : ℕ}

def bilinear (A : Finset α) (f : α → Vec d) (w : Param d) : ℂ :=
  ∑ x ∈ A, packet A f (weigh w (f x))

theorem bilinear_first (A : Finset α) (f : α → Vec d) (w : Param d) (hs : 1 ≤ s) :
    ‖bilinear A f w‖^(2*s) ≤ (A.card:ℝ)^(2*s-1) *
      ∑ x ∈ tuples s A, ‖packet A f (weigh w (gapVec f x))‖ := by
  unfold bilinear
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  refine (sum_power_bound A _ (fun _ _ => norm_nonneg _) (by omega : 1 ≤ 2*s)).trans ?_
  exact mul_le_mul_of_nonneg_left (switch_sum A f A f w s) (by positivity)

theorem tuples_card (A : Finset α) (s : ℕ) : (tuples s A).card = A.card^(2*s) := by
  rw [tuples,card_product,card_box,← pow_add,two_mul]

theorem double_exponent (hs : 1 ≤ s) :
    (2*s-1)*(2*s) + 2*s*(2*s-1) + 4*s = 8*s^2 := by
  have h : 2*s-1+1 = 2*s := by omega
  calc
    _ = 4*s*(2*s-1+1) := by ring
    _ = _ := by rw [h]; ring

theorem bilinear_bound (A : Finset α) (f : α → Vec d) {B : Finset (Vec d)}
    (hb : ∀ x ∈ tuples s A, gapVec f x ∈ B) (w : Param d) (hs : 1 ≤ s) :
    ‖bilinear A f w‖^(4*s^2) ≤ (A.card:ℝ)^(8*s^2-4*s) *
      (energy (box s A) (many f)^2 * ∑ z ∈ B, ‖packet B id (weigh w z)‖) := by
  rw [show 4*s^2 = 2*s*(2*s) by ring,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (bilinear_first A f w hs) _).trans ?_
  rw [mul_pow,← pow_mul]
  have h := (sum_power_bound (tuples s A)
      (fun x => ‖packet A f (weigh w (gapVec f x))‖)
      (fun _ _ => norm_nonneg _) (by omega : 1 ≤ 2*s)).trans
    (mul_le_mul_of_nonneg_left (gap_moment A f hb w) (by positivity))
  rw [tuples_card,Nat.cast_pow,← pow_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity :
      (0:ℝ) ≤ (A.card:ℝ)^((2*s-1)*(2*s)))).trans ?_
  rw [← mul_assoc,← pow_add,← double_exponent hs,Nat.add_sub_cancel]

end Moment

#print axioms Moment.bilinear_first
#print axioms Moment.double_exponent
#print axioms Moment.bilinear_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d s M : ℕ}

def spanZ (r : ℕ) : Finset ℤ :=
  (range (2*r+1)).image fun i : ℕ => (i:ℤ) - r

theorem into_span {z : ℤ} {r : ℕ} : z ∈ spanZ r ↔ -(r:ℤ) ≤ z ∧ z ≤ (r:ℤ) := by
  simp only [spanZ,mem_image,mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · intro h
    exact ⟨(z+(r:ℤ)).toNat,by omega,by omega⟩

theorem span_inj (r : ℕ) : Function.Injective (fun i : ℕ => (i:ℤ)-r) := by
  intro a b h
  dsimp at h
  omega

theorem span_card (r : ℕ) : (spanZ r).card = 2*r+1 := by
  rw [spanZ,card_image_of_injective _ (span_inj _),card_range]

def rect (d s M : ℕ) : Finset (Vec d) :=
  Fintype.piFinset fun i : Fin d => spanZ (s*M^(i.val+1))

theorem power_small {x : Fin s → ℕ} (hx : x ∈ box s (range M)) (k : ℕ) :
    0 ≤ power x 0 k ∧ power x 0 k ≤ (↑(s*M^k):ℤ) := by
  simp only [power,sub_zero]
  refine ⟨sum_nonneg fun _ _ => by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin s, (M:ℤ)^k := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) ?_ k
      exact_mod_cast (mem_range.mp (mem_box.mp hx i)).le
    _ = _ := by simp

theorem gap_mem (d : ℕ) {x : (Fin s → ℕ) × (Fin s → ℕ)}
    (hx : x ∈ tuples s (range M)) : gapVec (node d) x ∈ rect d s M := by
  have h := mem_product.mp hx
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [into_span,gapVec,Pi.sub_apply,power_node,power_node]
  have := power_small h.1 (i.val+1)
  have := power_small h.2 (i.val+1)
  omega

def geometric (r : ℕ) (u : ℝ) := ∑ z ∈ spanZ r, oscExp (u*z)
def cost (r : ℕ) (w : ℝ) := ∑ y ∈ spanZ r, ‖geometric r (w*y)‖

theorem packet_rect (w : Param d) :
    packet (rect d s M) id w = ∏ i, geometric (s*M^(i.val+1)) (w i) := by
  unfold geometric
  rw [prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [wave,id,angle,Complex.ofReal_sum,sum_mul,Complex.exp_sum,oscExp,Complex.ofReal_mul]

theorem cost_rect (w : Param d) :
    ∑ z ∈ rect d s M, ‖packet (rect d s M) id (weigh w z)‖ =
      ∏ i, cost (s*M^(i.val+1)) (w i) := by
  simp only [packet_rect,norm_prod,weigh,cost]
  rw [prod_univ_sum]
  rfl

theorem node_bound (M : ℕ) (w : Param d) (hs : 1 ≤ s) :
    ‖bilinear (range M) (node d) w‖^(4*s^2) ≤ (M:ℝ)^(8*s^2-4*s) *
      (J d s M ^ 2 * ∏ i, cost (s*M^(i.val+1)) (w i)) := by
  have h := bilinear_bound (range M) (node d) (B := rect d s M) (fun _ hx => gap_mem d hx) w hs
  rw [card_range,cost_rect] at h
  exact h

end Moment

#print axioms Moment.into_span
#print axioms Moment.power_small
#print axioms Moment.gap_mem
#print axioms Moment.packet_rect
#print axioms Moment.cost_rect
#print axioms Moment.node_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {r Q : ℕ} {u w : ℝ}

theorem osc_exp_add (x y : ℝ) : oscExp (x+y) = oscExp x * oscExp y := by
  rw [oscExp,oscExp,oscExp,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem osc_exp_lower (hu : |u| ≤ 1/2) : |u| ≤ 2*‖oscExp u-1‖ := by
  have hn : ‖(u:ℂ)*Complex.I‖ = |u| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have he := Complex.norm_exp_sub_one_sub_id_le (hn.le.trans (by linarith : |u| ≤ 1))
  rw [hn] at he
  have h := norm_sub_le (oscExp u-1) (oscExp u-1-u*Complex.I)
  rw [sub_sub_cancel,hn] at h
  change ‖oscExp u-1-u*Complex.I‖ ≤ |u|^2 at he
  nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hu)]

theorem geometric_telescope (r : ℕ) (u : ℝ) :
    ‖geometric r u‖ * ‖oscExp u-1‖ ≤ 2 := by
  let f : ℕ → ℂ := fun n => oscExp (u*((n:ℝ)-r))
  have ht : geometric r u * (oscExp u-1) = f (2*r+1)-f 0 := by
    rw [geometric,spanZ,sum_image (span_inj r).injOn,sum_mul,← sum_range_sub f]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sub _ (oscExp u) 1,mul_one,← osc_exp_add]
    simp only [Int.cast_sub,Int.cast_natCast,f,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  rw [← norm_mul,ht]
  refine (norm_sub_le _ _).trans ?_
  simp only [f,osc_norm]
  norm_num

theorem geometric_decay (r : ℕ) (hu : |u| ≤ 1/2) : ‖geometric r u‖ * |u| ≤ 4 := by
  have h := mul_le_mul_of_nonneg_left (osc_exp_lower hu) (norm_nonneg (geometric r u))
  linarith [geometric_telescope r u]

theorem geometric_max (hr : 1 ≤ r) (u : ℝ) : ‖geometric r u‖ ≤ 3*r := by
  unfold geometric
  refine (norm_sum_le _ _).trans ?_
  simp only [osc_norm,sum_const,span_card,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 2*r+1 ≤ 3*r by omega)

theorem cost_nonneg (r : ℕ) (w : ℝ) : 0 ≤ cost r w :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem cost_max (hr : 1 ≤ r) (w : ℝ) : cost r w ≤ 9*(r:ℝ)^2 := by
  unfold cost
  refine (sum_le_sum (fun (i : ℤ) _ => geometric_max hr (w*i))).trans ?_
  rw [sum_const,nsmul_eq_mul,span_card]
  calc
    _ ≤ 3*(r:ℝ)*(3*r) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2*r+1 ≤ 3*r by omega)) (by positivity)
    _ = _ := by ring

end Moment

#print axioms Moment.osc_exp_lower
#print axioms Moment.geometric_telescope
#print axioms Moment.geometric_decay
#print axioms Moment.geometric_max
#print axioms Moment.cost_max
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {r Q : ℕ} {w : ℝ} {y : ℤ}

theorem span_abs (hy : y ∈ spanZ r) : |(y:ℝ)| ≤ r := by
  rw [abs_le]
  have h := into_span.mp hy
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem outside_span (hQ : 1 ≤ Q) (hy : y ∉ spanZ (r/Q)) : (r:ℝ) ≤ |(y:ℝ)| * Q := by
  have h : r < y.natAbs * Q := by
    by_contra! hh
    have hi := (Nat.le_div_iff_mul_le hQ).mpr hh
    exact hy (into_span.mpr (by omega))
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast h.le

theorem geometric_good (hQ : 1 ≤ Q) (hw : |w| * r ≤ 1/2) (hL : (Q:ℝ)^2 ≤ |w| * (r:ℝ)^2)
    (hy : y ∈ spanZ r) (ho : y ∉ spanZ (r/Q)) :
    ‖geometric r (w*y)‖ * Q ≤ 4*r := by
  have hb : |w*y| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (span_abs hy) (abs_nonneg w)).trans hw
  have he := geometric_decay r hb
  have ht : (Q:ℝ)^2 ≤ |w*y| * (r*Q) := by
    rw [abs_mul]
    refine hL.trans ?_
    calc
      _ = |w| * ((r:ℝ) * r) := by rw [sq]
      _ ≤ |w| * ((|(y:ℝ)| * Q) * r) := by
        have := outside_span hQ ho
        gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < Q)
  rw [mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left ht (norm_nonneg (geometric r (w*y)))).trans ?_
  rw [← mul_assoc, mul_assoc 4]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem small_card (hq : Q ≤ r) :
    (((spanZ r).filter (fun y => y ∈ spanZ (r/Q))).card:ℝ)*Q ≤ 3*r := by
  have h : ((spanZ r).filter (fun y => y ∈ spanZ (r/Q))).card ≤ 2*(r/Q)+1 :=
    (card_le_card (fun _ hy => (mem_filter.mp hy).2)).trans_eq (span_card (r/Q))
  have hr : ((spanZ r).filter (fun y => y ∈ spanZ (r/Q))).card * Q ≤ 3*r := by
    refine (Nat.mul_le_mul_right Q h).trans ?_
    rw [add_mul,one_mul,mul_assoc]
    have := Nat.div_mul_le_self r Q
    omega
  exact_mod_cast hr

theorem cost_gain (hQ : 1 ≤ Q) (hq : Q ≤ r) (hw : |w| * r ≤ 1/2)
    (hL : (Q:ℝ)^2 ≤ |w| * (r:ℝ)^2) :
    cost r w * Q ≤ 21*(r:ℝ)^2 := by
  have hr := hQ.trans hq
  unfold cost
  rw [sum_mul]
  have hp (y : ℤ) (hy : y ∈ spanZ r) :
      ‖geometric r (w*y)‖ * Q ≤ 4*r + (if y ∈ spanZ (r/Q) then 3*(r:ℝ)*Q else 0) := by
    split
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (geometric_max hr _) (by positivity))
    · rw [add_zero]
      exact geometric_good hQ hw hL hy (by assumption)
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,span_card]
  have hc : (↑(2*r+1):ℝ) ≤ 3*r := by exact_mod_cast (show 2*r+1 ≤ 3*r by omega)
  have ht := small_card hq
  nlinarith only [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 4*r),
    mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 3*r)]

end Moment

#print axioms Moment.span_abs
#print axioms Moment.outside_span
#print axioms Moment.geometric_good
#print axioms Moment.small_card
#print axioms Moment.cost_gain
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d M s Q b : ℕ}

def band (b : ℕ) : Finset (Fin (128*b)) :=
  univ.filter fun i => 48*b ≤ i.val ∧ i.val < 52*b

theorem band_mem (i : Fin (128*b)) :
    i ∈ band b ↔ 48*b ≤ i.val ∧ i.val < 52*b := by simp [band]

theorem band_size (b : ℕ) : (band b).card = 4*b := by
  have h : (band b).card = (range (4*b)).card := by
    refine card_bij (fun i _ => i.val-48*b) ?_ ?_ ?_
    · intro i hi
      rw [band_mem] at hi
      rw [mem_range]
      omega
    · intro i hi j hj he
      rw [band_mem] at hi hj
      apply Fin.ext
      omega
    · intro j hj
      rw [mem_range] at hj
      refine ⟨⟨j+48*b,by omega⟩,(band_mem _).mpr ?_,?_⟩ <;> simp
      omega
  rwa [card_range] at h

def Good (s M Q j : ℕ) (w : ℝ) : Prop :=
  Q ≤ s*M^j ∧ |w| * (↑(s*M^j):ℝ) ≤ 1/2 ∧ (Q:ℝ)^2 ≤ |w| * (↑(s*M^j):ℝ)^2

def fee (s : ℕ) : ℝ := 21*(s:ℝ)^2

theorem prod_exponents (d : ℕ) : ∑ i : Fin d, (i.val+1) = diag d := by
  have h : ∑ i : Fin d, i.val = d*(d-1)/2 := by
    simpa [Finset.sum_range_id] using Fin.sum_univ_eq_sum_range (fun i => i) d
  rw [sum_add_distrib,h,add_comm]
  simp [diag]

theorem prod_cost (hs : 1 ≤ s) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    {w : Param d} (A : Finset (Fin d))
    (h : ∀ i ∈ A, Good s M Q (i.val+1) (w i)) :
    (∏ i, cost (s*M^(i.val+1)) (w i)) * (Q:ℝ)^A.card ≤
      fee s ^ d * (M:ℝ)^(2*diag d) := by
  have hi (i : Fin d) : cost (s*M^(i.val+1)) (w i) * (if i ∈ A then (Q:ℝ) else 1)
        ≤ 21*(↑(s*M^(i.val+1)):ℝ)^2 := by
    split
    · have ht := h i (by assumption)
      exact cost_gain hQ ht.1 ht.2.1 ht.2.2
    · rw [mul_one]
      refine (cost_max (Nat.one_le_iff_ne_zero.mpr (by positivity)) (w i)).trans ?_
      gcongr
      norm_num
  have ht := prod_le_prod (s := univ)
    (fun (i : Fin d) _ => mul_nonneg (cost_nonneg (s*M^(i.val+1)) (w i))
      (show (0:ℝ) ≤ if i ∈ A then (Q:ℝ) else 1 by split <;> positivity))
    (fun i _ => hi i)
  rw [prod_mul_distrib,prod_ite_mem_eq A (fun _ => (Q:ℝ)),prod_const] at ht
  refine ht.trans_eq ?_
  have he (i : Fin d) : 21*(↑(s*M^(i.val+1)):ℝ)^2 =
      fee s * ((M:ℝ)^(i.val+1))^2 := by
    rw [Nat.cast_mul,Nat.cast_pow,mul_pow,← mul_assoc,fee]
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Finset.prod_pow,prod_pow_eq_pow_sum,prod_exponents]
  rw [← pow_mul,Nat.mul_comm (diag d) 2]

end Moment

#print axioms Moment.band_size
#print axioms Moment.prod_exponents
#print axioms Moment.prod_cost
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {j b M s : ℕ} {T x : ℝ}

def coeff (T x : ℝ) (j : ℕ) : ℝ := T*(-1)^j/((j:ℝ)*x^j)
def taylor (d : ℕ) (T x : ℝ) : Param d := fun i => coeff T x (i.val+1)

theorem coeff_abs (hx : 0 ≤ x) : |coeff T x j| = |T|/((j:ℝ)*x^j) := by
  rw [coeff,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*x^j)]

theorem coeff_max (hM : 1 ≤ (M:ℝ)) (hs : 2*(s:ℝ) ≤ M)
    (hj : 1 ≤ j) (hk : 128*b+1 ≤ 3*j) (hx : (M:ℝ)^4 ≤ x)
    (hT : |T| ≤ (M:ℝ)^(128*b)) :
    |coeff T x j| * (↑(s*M^j):ℝ) ≤ 1/2 := by
  have h0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [coeff_abs h0.le,Nat.cast_mul,Nat.cast_pow,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ = |T| * (2*s) * (M:ℝ)^j := by ring
    _ ≤ (M:ℝ)^(128*b) * M * (M:ℝ)^j := by gcongr
    _ = (M:ℝ)^(128*b+1+j) := by rw [pow_add,pow_succ]
    _ ≤ (M:ℝ)^(4*j) := pow_le_pow_right₀ hM (by omega)
    _ ≤ x^j := by rw [pow_mul];gcongr
    _ ≤ (j:ℝ)*x^j := le_mul_of_one_le_left (by positivity) hj'

theorem power_fits (hM : (32:ℝ)^4 ≤ M) (hx : 0 ≤ x) (hu : x ≤ 32*(M:ℝ)^4)
    (hj : j ≤ 52*b) : x^j ≤ (M:ℝ)^(2*j+117*b) := by
  have hm : 1 ≤ (M:ℝ) := by linarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp ?_
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx hu j) 4).trans ?_
  rw [mul_pow,mul_pow,← pow_mul (32:ℝ),Nat.mul_comm j 4,pow_mul (32:ℝ)]
  calc
    _ ≤ (M:ℝ)^j * (((M:ℝ)^4)^j)^4 := by gcongr
    _ = (M:ℝ)^(j+4*j*4) := by rw [pow_add,pow_mul _ (4*j),pow_mul]
    _ ≤ _ := by rw [← pow_mul];exact pow_le_pow_right₀ hm (by omega)

theorem coeff_min (hb : 128 ≤ 3*b) (hM : (32:ℝ)^4 ≤ M)
    (hj : 1 ≤ j) (hk : j ≤ 52*b) (hs : j ≤ s^2)
    (hx : 0 < x) (hu : x ≤ 32*(M:ℝ)^4)
    (hT : (M:ℝ)^(128*b) ≤ |T| * (M:ℝ)^128) :
    (↑(M^(4*b)):ℝ)^2 ≤ |coeff T x j| * (↑(s*M^j):ℝ)^2 := by
  have hm : 1 ≤ (M:ℝ) := by linarith
  have he : (M:ℝ)^(8*b+117*b) ≤ |T| := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < (M:ℝ)^128)
    rw [← pow_add]
    exact (pow_le_pow_right₀ hm (by omega : 8*b+117*b+128 ≤ 128*b)).trans hT
  have hs' : (j:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast hs
  have hp := power_fits hM hx.le hu hk
  rw [coeff_abs hx.le,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((M:ℝ)^(4*b))^2 * ((s:ℝ)^2 * (M:ℝ)^(2*j+117*b)) := by gcongr
    _ = (M:ℝ)^(8*b+117*b) * ((s:ℝ)*M^j)^2 := by
      rw [pow_add _ (2*j),Nat.mul_comm 2 j,pow_mul (M:ℝ) j,
        pow_add _ (8*b),show 8*b=4*b*2 by omega,pow_mul (M:ℝ) (4*b)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

end Moment

#print axioms Moment.coeff_abs
#print axioms Moment.coeff_max
#print axioms Moment.power_fits
#print axioms Moment.coeff_min
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {b d M : ℕ}

def budget (b : ℕ) := 10^22*b^2

def Large (b M : ℕ) : Prop :=
  10^8 ≤ b ∧ height (128*b) ^ budget b ≤ M

theorem large_degree (h : Large b M) : 10000000000 ≤ 128*b := by
  have := h.1
  norm_num at this
  omega

theorem large_base (h : Large b M) : (32:ℝ)^4 ≤ M := by
  have hd := large_degree h
  have hb := h.1
  have he : 1 ≤ budget b := by
    have hb' : 0 < b := by norm_num at hb;omega
    unfold budget
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h0 : 32^4 ≤ height (128*b) := by unfold height; norm_num; omega
  have ht : 32^4 ≤ M := h0.trans ((le_self_pow₀ (by omega) (by omega : budget b ≠ 0)).trans h.2)
  exact_mod_cast ht

theorem order_range (hd : 10000000000 ≤ d) :
    d ≤ order d ∧ 2*order d ≤ height d ^ 3 := by
  rw [order_value]
  have h1 : d ≤ d^2 := by nlinarith
  refine ⟨by omega,?_⟩
  calc
    _ = 100000 * d^2 := by ring
    _ ≤ d*d^2 := Nat.mul_le_mul_right _ (by omega)
    _ = d^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by unfold height;omega) _

theorem large_order (h : Large b M) : 2*(order (128*b):ℝ) ≤ M := by
  have hb : 1 ≤ b := by have := h.1;norm_num at this;omega
  have h0 : 3 ≤ budget b := by
    have := one_le_pow₀ hb (n:=2)
    unfold budget
    norm_num
    omega
  have hs := (order_range (large_degree h)).2
  have ht := hs.trans ((Nat.pow_le_pow_right (by unfold height;omega) h0).trans h.2)
  exact_mod_cast ht

theorem fee_limit (hd : 10000000000 ≤ d) :
    fee (order d) ≤ (height d:ℝ)^9 := by
  have hs : order d ≤ height d^3 := by have := (order_range hd).2;omega
  have ht : 21 ≤ height d^3 := by have := order_range hd;omega
  unfold fee
  have he : 21 * order d^2 ≤ height d^9 := by
    calc
      _ ≤ height d^3 * (height d^3)^2 := by gcongr
      _ = _ := by ring
  exact_mod_cast he

theorem budget_room (hb : 1 ≤ b) :
    room (128*b)*(2*last (128*b)+1)*2+9*(128*b) ≤ budget b * b^2 := by
  have h1 : b ≤ b^4 := le_self_pow₀ hb (by decide)
  have h2 : b^3 ≤ b^4 := Nat.pow_le_pow_right hb (by decide)
  unfold last room budget
  nlinarith only [h1,h2,Nat.zero_le (b^4)]

theorem budget_paid (h : Large b M) :
    stage (128*b) (last (128*b)) ^ 2 * fee (order (128*b)) ^ (128*b) ≤ (M:ℝ)^(b^2) := by
  have hb : 1 ≤ b := by have := h.1;norm_num at this;omega
  let d := 128*b
  have hd := large_degree h
  have hm : (height d:ℝ)^budget b ≤ M := by exact_mod_cast h.2
  have hh := height_two d
  change stage d (last d) ^ 2 * fee (order d) ^ d ≤ _
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold fee; positivity) (fee_limit hd) d) (sq_nonneg _)).trans ?_
  rw [stage,charge,← pow_mul _ (room d),← pow_mul,← pow_mul,← pow_add]
  refine (pow_le_pow_right₀ (by linarith : 1 ≤ (height d:ℝ)) (budget_room hb)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hm _

end Moment

#print axioms Moment.large_degree
#print axioms Moment.large_base
#print axioms Moment.order_range
#print axioms Moment.large_order
#print axioms Moment.fee_limit
#print axioms Moment.budget_room
#print axioms Moment.budget_paid
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {b M : ℕ} {x T : ℝ}

theorem large_one (h : Large b M) : 1 ≤ M := by
  have h0 := large_base h
  exact_mod_cast (show 1 ≤ (M:ℝ) by linarith)

theorem band_good (h : Large b M) (hx : (M:ℝ)^4 ≤ x) (hu : x ≤ 32*(M:ℝ)^4)
    (hL : (M:ℝ)^(128*b) ≤ |T| * (M:ℝ)^128) (hU : |T| ≤ (M:ℝ)^(128*b)) :
    ∀ i ∈ band b, Good (order (128*b)) M (M^(4*b)) (i.val+1) (taylor (128*b) T x i) := by
  intro i hi
  rw [band_mem] at hi
  have hd := large_degree h
  have hs := (order_range hd).1
  have h0 := large_one h
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine ⟨?_,coeff_max (by exact_mod_cast h0) (large_order h) (by omega) (by omega) hx hU,?_⟩
  · refine (Nat.pow_le_pow_right h0 (by omega : 4*b ≤ i.val+1)).trans ?_
    exact le_mul_of_one_le_left (by omega) (by omega)
  · have hs' : order (128*b) ≤ order (128*b)^2 := le_self_pow₀ (by omega) (by decide)
    exact coeff_min (by omega) (large_base h) (by omega) (by omega) (by omega) hx0 hu hL

theorem band_cost (h : Large b M) (hx : (M:ℝ)^4 ≤ x) (hu : x ≤ 32*(M:ℝ)^4)
    (hL : (M:ℝ)^(128*b) ≤ |T| * (M:ℝ)^128) (hU : |T| ≤ (M:ℝ)^(128*b)) :
    (∏ i, cost (order (128*b)*M^(i.val+1)) (taylor (128*b) T x i)) * (M:ℝ)^(16*b^2)
      ≤ fee (order (128*b)) ^ (128*b) * (M:ℝ)^(2*diag (128*b)) := by
  have hd := large_degree h
  have hs := (order_range hd).1
  have ht := prod_cost (by omega) (large_one h) (one_le_pow₀ (large_one h))
    (band b) (band_good h hx hu hL hU)
  rwa [band_size,Nat.cast_pow,← pow_mul,show 4*b*(4*b)=16*b^2 by ring] at ht

theorem excess {d : ℕ} (hd : 10000000000 ≤ d) :
    100000*(2*diag d) ≤ 100000*(2*saving d)+7*d^2 := by
  have h1 : 2*diag d ≤ d^2+2*d := by
    have h0 : 2*(d*(d-1)/2) ≤ d*(d-1) := by omega
    unfold diag
    nlinarith only [h0,Nat.mul_le_mul_left d (Nat.sub_le d 1)]
  have h2 : 200000*d ≤ d^2 := by nlinarith
  have h3 : 49997*d^2 ≤ 100000*saving d := last_gain hd
  omega

theorem exp_total (hd : 10000000000 ≤ 128*b) :
    let d := 128*b
    let s := order d
    8*s^2-4*s+(2*s-saving d)*2+2*diag d ≤ 8*s^2+2*b^2 := by
  have h1 := excess hd
  have h2 : 7*(128*b)^2 ≤ 100000*(2*b^2) := by nlinarith
  have h3 : saving (128*b) ≤ 2*order (128*b) := by
    rw [order_value]
    have : saving (128*b) ≤ (128*b)^2 := gain_size le_rfl
    omega
  have h4 : 4*order (128*b) ≤ 8*order (128*b)^2 := by nlinarith
  dsimp only
  omega

end Moment

#print axioms Moment.band_good
#print axioms Moment.band_cost
#print axioms Moment.excess
#print axioms Moment.exp_total
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {b d s a M : ℕ} {J₀ C F P Z : ℝ}

theorem balance (hM : 1 ≤ M) (hJ : 0 ≤ J₀) (hP : 0 ≤ P)
    (hZ : Z ≤ (M:ℝ)^(8*s^2-4*s)*(J₀^2*P))
    (hj : J₀ ≤ C * (M:ℝ)^(2*s-a)) (hp : P*(M:ℝ)^(16*b^2) ≤ F*(M:ℝ)^(2*d))
    (hf : C^2*F ≤ (M:ℝ)^(b^2))
    (he : 8*s^2-4*s+(2*s-a)*2+2*d ≤ 8*s^2+2*b^2) :
    Z*(M:ℝ)^(12*b^2) ≤ ((M:ℝ)^2)^(4*s^2) := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have ht := pow_le_pow_left₀ hJ hj 2
  have hv : Z*(M:ℝ)^(16*b^2) ≤ (M:ℝ)^(8*s^2+3*b^2) := by
    calc
      _ ≤ (M:ℝ)^(8*s^2-4*s)*(J₀^2*P)*(M:ℝ)^(16*b^2) := by gcongr
      _ = (M:ℝ)^(8*s^2-4*s)*(J₀^2*(P*(M:ℝ)^(16*b^2))) := by ring
      _ ≤ (M:ℝ)^(8*s^2-4*s)*((C*(M:ℝ)^(2*s-a))^2*(F*(M:ℝ)^(2*d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ht hp (by positivity) (sq_nonneg _)) (by positivity)
      _ = C^2*F*(M:ℝ)^(8*s^2-4*s+(2*s-a)*2+2*d) := by
        rw [pow_add _ _ (2*d),pow_add _ _ ((2*s-a)*2),pow_mul _ (2*s-a)]
        ring
      _ ≤ (M:ℝ)^(b^2)*(M:ℝ)^(8*s^2-4*s+(2*s-a)*2+2*d) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ ≤ _ := by rw [← pow_add];exact pow_le_pow_right₀ hm (by omega)
  refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < (M:ℝ)^(4*b^2))
  rw [mul_assoc,← pow_add,← pow_mul,← pow_add,show 12*b^2+4*b^2=16*b^2 by ring]
  exact hv.trans (pow_le_pow_right₀ hm (by nlinarith))

theorem bilinear_saving {T x : ℝ} (h : Large b M)
    (hx : (M:ℝ)^4 ≤ x) (hu : x ≤ 32*(M:ℝ)^4)
    (hL : (M:ℝ)^(128*b) ≤ |T| * (M:ℝ)^128) (hU : |T| ≤ (M:ℝ)^(128*b)) :
    ‖bilinear (range M) (node (128*b)) (taylor (128*b) T x)‖^(4*order (128*b)^2)
      * (M:ℝ)^(12*b^2) ≤ ((M:ℝ)^2)^(4*order (128*b)^2) := by
  have hd := large_degree h
  have hs := (order_range hd).1
  have hP := band_cost h hx hu hL hU
  have hj := (moment_bound hd M).1
  refine balance (large_one h) ?_ ?_ (node_bound M _ (by omega)) hj hP
    (budget_paid h) (exp_total hd)
  · exact energy_nonneg _ _
  · exact prod_nonneg fun _ _ => cost_nonneg _ _

#check bilinear_saving

end Moment

#print axioms Moment.balance
#print axioms Moment.bilinear_saving
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d M : ℕ} {x T m z : ℝ}

def polyLog (d : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range d, z^(i+1)/((i:ℝ)+1)

theorem poly_angle (d u v : ℕ) (x T : ℝ) :
    angle (weigh (taylor d T x) (node d u)) (node d v) =
      T*polyLog d (-((u:ℝ)*v)/x) := by
  unfold angle polyLog
  rw [mul_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [weigh,taylor,node,coeff,Int.cast_pow,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
  rw [div_pow,← neg_one_mul ((u:ℝ)*v),mul_pow,mul_pow (u:ℝ)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem poly_bound (hm : 2 ≤ m) (hz : |z| * m^2 ≤ 1) (hT : |T| ≤ m^d) :
    |T*(polyLog d z + Real.log (1-z))| ≤ 1/m := by
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hzs := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ m^2 by nlinarith) (abs_nonneg z)
  have hz1 : |z| ≤ 1/2 := by linarith
  have hz2 : |z| ≤ 1/m^2 := (le_div_iff₀ (by positivity)).mpr hz
  have he := Real.abs_log_sub_add_sum_range_le (by linarith : |z| < 1) d
  rw [abs_mul]
  refine (mul_le_mul hT he (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) hm0,one_mul]
  calc
    _ ≤ m^d * (1/m^2)^(d+1)*m := by gcongr
    _ = 1 / m^(d+1) := by
      rw [div_pow,one_pow,← pow_mul,show 2*(d+1)=(d+1)+(d+1) by omega,
        pow_add m (d+1) (d+1),pow_succ m d]
      field_simp
    _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (hm.trans (le_self_pow₀ hm1 (by omega)))
    _ ≤ _ := by linarith

theorem poly_step (hM : 2 ≤ (M:ℝ)) (hx : (M:ℝ)^4 ≤ x)
    (hT : |T| ≤ (M:ℝ)^d) {u v : ℕ} (hu : u ≤ M) (hv : v ≤ M) :
    |(-T*Real.log x + angle (weigh (taylor d T x) (node d u)) (node d v)) -
      (-T*Real.log (x+(u:ℝ)*v))| ≤ 1/M := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  let z := -((u:ℝ)*v)/x
  have hz : |z| * (M:ℝ)^2 ≤ 1 := by
    unfold z
    rw [abs_div,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ u*v),
      abs_of_pos hx0,div_mul_eq_mul_div,div_le_iff₀ hx0,one_mul]
    refine le_trans ?_ hx
    calc
      _ ≤ (M:ℝ)*M*(M:ℝ)^2 := by gcongr
      _ = _ := by ring
  have he : Real.log (1-z) = Real.log (x+(u:ℝ)*v) - Real.log x := by
    rw [show 1-z = (x+(u:ℝ)*v)/x by unfold z;field_simp;ring,
      Real.log_div (by positivity) hx0.ne']
  have h := poly_bound hM hz hT
  rw [he] at h
  rw [poly_angle]
  refine le_trans (le_of_eq ?_) h
  unfold z
  congr 1
  ring

end Moment

#print axioms Moment.poly_angle
#print axioms Moment.poly_bound
#print axioms Moment.poly_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {d M : ℕ} {x y L T : ℝ}

theorem osc_exp_diff (h : |x-y| ≤ L) (hL : L ≤ 1) :
    ‖oscExp x - oscExp y‖ ≤ 2*L := by
  have ht : ‖((x-y:ℝ):ℂ)*Complex.I‖ = |x-y| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have he : oscExp x - oscExp y = (oscExp (x-y)-1)*oscExp y := by
    rw [sub_mul,one_mul,← osc_exp_add,sub_add_cancel]
  rw [he,norm_mul,osc_norm,mul_one]
  exact (Complex.norm_exp_sub_one_le (ht.le.trans (h.trans hL))).trans
    (mul_le_mul_of_nonneg_left (ht.le.trans h) (by norm_num))

def logarithmic (T : ℝ) (x : ℝ) := oscExp (-T*Real.log x)

def shifted (M : ℕ) (T x : ℝ) := ∑ u ∈ range M, ∑ v ∈ range M, logarithmic T (x+(u:ℝ)*v)

theorem pair_error (hM : 2 ≤ (M:ℝ)) (hx : (M:ℝ)^4 ≤ x)
    (hT : |T| ≤ (M:ℝ)^d) {u v : ℕ} (hu : u ≤ M) (hv : v ≤ M) :
    ‖logarithmic T x * wave (weigh (taylor d T x) (node d u)) (node d v) -
       logarithmic T (x+(u:ℝ)*v)‖ ≤ 2*(1/(M:ℝ)) := by
  have h : 1/(M:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he := osc_exp_diff (poly_step hM hx hT hu hv) h
  rw [osc_exp_add] at he
  exact he

theorem shifted_error (hM : 2 ≤ (M:ℝ)) (hx : (M:ℝ)^4 ≤ x)
    (hT : |T| ≤ (M:ℝ)^d) :
    ‖shifted M T x‖ ≤ ‖bilinear (range M) (node d) (taylor d T x)‖ + 2*M := by
  let V := bilinear (range M) (node d) (taylor d T x)
  have he : ‖logarithmic T x * V - shifted M T x‖ ≤ 2*M := by
    simp only [V,bilinear,packet,shifted,mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hu (u : ℕ) (hu : u ∈ range M) :
        ‖∑ v ∈ range M, (logarithmic T x * wave (weigh (taylor d T x) (node d u))
          (node d v)-logarithmic T (x+(u:ℝ)*v))‖ ≤ 2 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun v hv =>
        pair_error hM hx hT (mem_range.mp hu).le (mem_range.mp hv).le)).trans ?_)
      rw [sum_const,nsmul_eq_mul,card_range]
      exact le_of_eq (by field_simp)
    refine (sum_le_sum hu).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
  have h := norm_sub_le (logarithmic T x*V) (logarithmic T x*V-shifted M T x)
  rw [sub_sub_cancel,norm_mul,show ‖logarithmic T x‖ = 1 from osc_norm _,one_mul] at h
  exact h.trans (add_le_add le_rfl he)

end Moment

#print axioms Moment.osc_exp_diff
#print axioms Moment.pair_error
#print axioms Moment.shifted_error
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {a b N M : ℕ}

def displaced (T : ℝ) (a b k : ℕ) : ℂ :=
  ∑ n ∈ Ico a b, (fun m : ℕ => logarithmic T m) (n+k)

theorem bridge_sum (T : ℝ) (a b : ℕ) :
    displaced T a b 0 = oscSum (fun u => -T * Real.log u) a b := by
  simp only [displaced,oscSum,logarithmic,Nat.add_zero]

theorem edge_segment (T : ℝ) (a k : ℕ) :
    ‖∑ n ∈ Ico a (a+k), logarithmic T n‖ ≤ k := by
  refine (norm_sum_le _ _).trans ?_
  simp [logarithmic,osc_norm]

theorem edge_cost (T : ℝ) (a b k : ℕ) :
    ‖displaced T a b 0 - displaced T a b k‖ ≤ 2*(k:ℝ) := by
  by_cases h : a ≤ b
  · have he : displaced T a b 0 - displaced T a b k =
        (∑ n ∈ Ico a (a+k), logarithmic T n) - ∑ n ∈ Ico b (b+k), logarithmic T n := by
      let f := fun n : ℕ => logarithmic T n
      change (∑ n ∈ Ico a b, f (n+0)) - (∑ n ∈ Ico a b, f (n+k)) =
        (∑ n ∈ Ico a (a+k), f n) - ∑ n ∈ Ico b (b+k), f n
      simp only [Nat.add_zero]
      rw [sum_Ico_add',sum_Ico_eq_sub f h,sum_Ico_eq_sub f (Nat.add_le_add_right h k),
        sum_Ico_eq_sub f (Nat.le_add_right a k),sum_Ico_eq_sub f (Nat.le_add_right b k)]
      ring
    rw [he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (edge_segment T a k) (edge_segment T b k))
  have hh : Ico a b = ∅ := Ico_eq_empty_of_le (le_of_not_ge h)
  simp only [displaced,hh,sum_empty,sub_zero,norm_zero]
  positivity

theorem change_order (T : ℝ) (a b M : ℕ) :
    ∑ u ∈ range M, ∑ v ∈ range M, displaced T a b (u*v) =
      ∑ n ∈ Ico a b, shifted M T n := by
  simp only [displaced,Nat.cast_add,Nat.cast_mul,shifted]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem displace_estimate (T : ℝ) (a b M : ℕ) :
    ‖(M:ℂ)^2 * displaced T a b 0 - ∑ n ∈ Ico a b, shifted M T n‖ ≤
      (M:ℝ)^2*(2*(M:ℝ)^2) := by
  have he : (M:ℂ)^2 * displaced T a b 0 =
      ∑ _ ∈ range M, ∑ _ ∈ range M, displaced T a b 0 := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,sq, mul_assoc]
  rw [he,← change_order,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi (u v : ℕ) (hu : u ∈ range M) (hv : v ∈ range M) :
      ‖displaced T a b 0 - displaced T a b (u*v)‖ ≤ 2*(M:ℝ)^2 := by
    refine (edge_cost _ _ _ _).trans ?_
    rw [Nat.cast_mul,sq]
    have := mem_range.mp hu
    have := mem_range.mp hv
    gcongr
  have hj (u : ℕ) (hu : u ∈ range M) :
      ‖(∑ _ ∈ range M, displaced T a b 0) - ∑ v ∈ range M, displaced T a b (u*v)‖ ≤
        M*(2*(M:ℝ)^2) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun v hv => hi u v hu hv)).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_range]
  refine (sum_le_sum hj).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,sq (M:ℝ),mul_assoc]

end Moment

#print axioms Moment.edge_segment
#print axioms Moment.edge_cost
#print axioms Moment.change_order
#print axioms Moment.displace_estimate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {a c M N b : ℕ} {T y : ℝ}

theorem sum_estimate {R : ℝ} (ha : N ≤ a) (hc : c ≤ 2*N) (M : ℕ) (T : ℝ)
    (hr : 0 ≤ R) (h : ∀ n ∈ Ico a c, ‖shifted M T n‖ ≤ R) :
    (M:ℝ)^2 * ‖oscSum (fun u => -T * Real.log u) a c‖ ≤
      (M:ℝ)^2*(2*(M:ℝ)^2) + N*R := by
  have hv : ‖∑ n ∈ Ico a c, shifted M T n‖ ≤ N*R := by
    refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show c-a ≤ N by omega)) hr
  have he := (norm_add_le ((M:ℂ)^2 * displaced T a c 0 - ∑ n ∈ Ico a c, shifted M T n)
    (∑ n ∈ Ico a c, shifted M T n)).trans (add_le_add (displace_estimate T a c M) hv)
  rwa [sub_add_cancel,norm_mul,norm_pow,Complex.norm_natCast,bridge_sum] at he

theorem transfer {m n z : ℝ} (hm : 1 ≤ m) (hn : m^4 ≤ n) (hy : 8 ≤ y) (hy' : y^2 ≤ m)
    (h : m^2*z ≤ m^2*(2*m^2)+n*(m^2/y^2+2*m)) : z ≤ n/y := by
  have hm0 : 0 < m := by linarith
  have hy0 : 0 < y := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : m^2*(2*m^2) ≤ n*(2*m) := by
    calc
      _ = m^4*2 := by ring
      _ ≤ n*(2*m) := by gcongr;linarith
  have h2 : 4*m ≤ 4*(m^2/y^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hy' hm0.le]
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hm0)
  refine h.trans ?_
  calc
    _ ≤ n*(2*m) + n*(m^2/y^2+2*m) := by gcongr
    _ = n * (m^2/y^2+4*m) := by ring
    _ ≤ n * (m^2/y^2+4*(m^2/y^2)) := by gcongr
    _ = m^2*(n/y)*(5/y) := by field_simp;ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ hy0).mpr (by linarith))

theorem osc_estimate (h : Large b M) (hn : M^4 ≤ N) (hn' : N ≤ (2*M)^4)
    (ha : N ≤ a) (hc : c ≤ 2*N)
    (hL : (M:ℝ)^(128*b) ≤ |T| * (M:ℝ)^128) (hU : |T| ≤ (M:ℝ)^(128*b))
    (hy : 8 ≤ y) (hy' : y^2 ≤ M)
    (hscale : (y^2)^(4*order (128*b)^2) ≤ (M:ℝ)^(12*b^2)) :
    ‖oscSum (fun u => -T * Real.log u) a c‖ ≤ (N:ℝ)/y := by
  have hd := large_degree h
  have hs := (order_range hd).1
  have hM := large_base h
  have hyp : 0 < y := by linarith
  have hm : 1 ≤ (M:ℝ) := by linarith
  have hN : (M:ℝ)^4 ≤ N := by exact_mod_cast hn
  apply transfer hm hN hy hy'
  refine sum_estimate ha hc M T (by positivity) ?_
  intro n hmem
  rw [mem_Ico] at hmem
  have hx : (M:ℝ)^4 ≤ n := by exact_mod_cast hn.trans (ha.trans hmem.1)
  have hu : (n:ℝ) ≤ 32*(M:ℝ)^4 := by
    have he : n ≤ 32*M^4 := by
      refine (hmem.2.le.trans hc).trans ?_
      rw [mul_pow] at hn'
      norm_num at hn'
      omega
    exact_mod_cast he
  refine (shifted_error (by linarith) hx hU).trans (add_le_add ?_ le_rfl)
  rw [le_div_iff₀ (by positivity)]
  have hv := bilinear_saving h hx hu hL hU
  have ho : 0 < order (128*b) := by omega
  have hp : 4*order (128*b)^2 ≠ 0 := by positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hp).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hscale (by positivity)).trans hv

end Moment

#print axioms Moment.sum_estimate
#print axioms Moment.transfer
#print axioms Moment.osc_estimate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {b K N M : ℕ} {T q : ℝ}

def baseOrder : ℕ := 128*10^8

theorem fifth (hm : 16 ≤ M) (hn' : N ≤ (2*M)^4) : (N:ℝ) ≤ (M:ℝ)^5 := by
  have h : N ≤ M^5 := by
    refine hn'.trans ?_
    rw [mul_pow,pow_succ' M 4]
    exact Nat.mul_le_mul_right _ hm
  exact_mod_cast h

theorem choose_band (hm : 16 ≤ M) (hn : M^4 ≤ N) (hn' : N ≤ (2*M)^4)
    (ht : (N:ℝ)^baseOrder < |T|) (hT : |T| ≤ (N:ℝ)^K) :
    ∃ b : ℕ, 10^8 ≤ b ∧ b ≤ K ∧
      (M:ℝ)^(128*b) ≤ |T| * (M:ℝ)^128 ∧ |T| ≤ (M:ℝ)^(128*b) := by
  have hm1 : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hm' : M ≤ N := (le_self_pow₀ (by omega : 1 ≤ M) (by decide : (4:ℕ) ≠ 0)).trans hn
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn5 := fifth hm hn'
  have h0 : 1 < (M:ℝ)^128 := one_lt_pow₀ hm1 (by decide)
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near ((one_le_pow₀ hn1).trans ht.le) h0
  rw [← pow_mul] at h1 h2
  have h3 : (M:ℝ)^baseOrder < (M:ℝ)^(128*(k+1)) :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm' : (M:ℝ) ≤ N) _).trans_lt
      (ht.trans h2)
  have h4 : (M:ℝ)^(128*k) ≤ (M:ℝ)^(5*K) := by
    rw [pow_mul _ 5]
    exact h1.trans (hT.trans (pow_le_pow_left₀ (by positivity) hn5 _))
  have ha := (pow_lt_pow_iff_right₀ hm1).mp h3
  have hb := (pow_le_pow_iff_right₀ hm1).mp h4
  unfold baseOrder at ha
  refine ⟨k+1,by omega,by omega,?_,h2.le⟩
  rw [Nat.mul_succ,pow_add]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem scale_order {A : ℝ} (hk : b ≤ K) (hA : 10^20 ≤ A) :
    20*(↑(4*order (128*b)^2 : ℕ):ℝ) ≤ (↑(12*b^2 : ℕ):ℝ)*(A*(K:ℝ)^2) := by
  have he : (b:ℝ) ≤ K := by exact_mod_cast hk
  rw [order_value]
  push_cast
  calc
    _ ≤ 12*(b:ℝ)^2*(10^20*(b:ℝ)^2) := by nlinarith only [show (0:ℝ) ≤ (b:ℝ)^4 by positivity]
    _ ≤ _ := by gcongr

theorem scale_base (hq : 32 ≤ q)
    (hm : 16 ≤ M) (hn' : N ≤ (2*M)^4) :
    ((N:ℝ)^(2*(1/q)))^2 ≤ M := by
  have hn5 := fifth hm hn'
  have h0 : 0 < q := by linarith
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) hn5 (by positivity)).trans ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_self_of_one_le hm1 (by push_cast;field_simp;linarith)

end Moment

#print axioms Moment.choose_band
#print axioms Moment.scale_order
#print axioms Moment.scale_base
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {b K N M : ℕ} {A T q : ℝ}

theorem scale_exponent (hq : 32 ≤ q) (hm : 16 ≤ M) (hn' : N ≤ (2*M)^4)
    (h : 20*(↑(4*order (128*b)^2 : ℕ):ℝ) ≤ (↑(12*b^2 : ℕ):ℝ)*q) :
    (((N:ℝ)^(2*(1/q)))^2)^(4*order (128*b)^2) ≤ (M:ℝ)^(12*b^2) := by
  have h0 : 0 < q := by linarith
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) (fifth hm hn') (by positivity)).trans ?_
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast _ (12*b^2)]
  apply Real.rpow_le_rpow_of_exponent_le hm1
  rw [show (↑(5:ℕ):ℝ)*(2*(1/q)*(↑(2:ℕ):ℝ)*↑(4*order (128*b)^2 : ℕ)) =
    20*(↑(4*order (128*b)^2 : ℕ):ℝ)/q by push_cast;ring]
  exact (div_le_iff₀ h0).mpr h

theorem high_sum (hM : height (128*K) ^ budget K ≤ M)
    (hm : 16 ≤ M) (hn : M^4 ≤ N) (hn' : N ≤ (2*M)^4)
    (ht : (N:ℝ)^baseOrder < |T|) (hT : |T| ≤ (N:ℝ)^K) {a c : ℕ} (ha : N ≤ a)
    (hc : c ≤ 2*N) (hA : 10^20 ≤ A) (hq : 32 ≤ A*(K:ℝ)^2)
    (hy : 8 ≤ (N:ℝ)^(2*(1/(A*(K:ℝ)^2)))) :
    ‖oscSum (fun u => -T * Real.log u) a c‖ ≤ (N:ℝ)^((1:ℝ)-2*(1/(A*(K:ℝ)^2))) := by
  obtain ⟨b,hb,hk,hL,hU⟩ := choose_band hm hn hn' ht hT
  have h : Large b M := by
    refine ⟨hb,le_trans ?_ hM⟩
    unfold height budget
    gcongr
    omega
  have h0 : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ) < (M:ℝ)^4)
    (by exact_mod_cast hn)
  rw [Real.rpow_sub h0,Real.rpow_one]
  exact osc_estimate h hn hn' ha hc hL hU hy (scale_base hq hm hn')
    (scale_exponent hq hm hn' (scale_order hk hA))

end Moment

#print axioms Moment.scale_exponent
#print axioms Moment.high_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {K N M : ℕ} {A : ℝ}

def spanLog (K : ℕ) : ℝ := 1 + Real.log K
def floorSize (K : ℕ) : ℝ := (K:ℝ)^2 * spanLog K

theorem spanLog_ge (hk : 1 ≤ K) : 1 ≤ spanLog K :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ K))

theorem floorSize_ge (hk : 1 ≤ K) : 1 ≤ floorSize K :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hk : (1:ℝ) ≤ K)) (spanLog_ge hk)

theorem height_log (hk : 1 ≤ K) : Real.log (height (128*K)) ≤ 264*spanLog K := by
  have hh : (height (128*K):ℝ) ≤ 264*K := by
    exact_mod_cast (show height (128*K) ≤ 264*K by unfold height;omega)
  refine (Real.log_le_log (by unfold height;positivity) hh).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),spanLog]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 264),
    Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ K)]

theorem factor_gate (hk : 1 ≤ K) (hn : 1 ≤ N) (hc : 10^26 * floorSize K ≤ Real.log N)
    (hn' : N ≤ (2*M)^4) : 16 ≤ M ∧ height (128*K) ^ budget K ≤ M := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have hm : 16 ≤ M := by
    by_contra! hl
    have he : (N:ℝ) ≤ (32:ℝ)^4 := by
      exact_mod_cast hn'.trans (Nat.pow_le_pow_left (by omega : 2*M ≤ 32) 4)
    have ht := Real.log_le_log hp he
    rw [Real.log_pow] at ht
    norm_num at ht
    linarith [floorSize_ge hk,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  refine ⟨hm,?_⟩
  have hx := Real.log_le_log hp (fifth hm hn')
  rw [Real.log_pow] at hx
  norm_num at hx
  have he : (height (128*K):ℝ)^budget K ≤ M := by
    rw [← Real.log_le_log_iff (by unfold height;positivity) (by positivity),Real.log_pow]
    have hz := mul_le_mul_of_nonneg_left (height_log hk)
      (by positivity : (0:ℝ) ≤ (budget K:ℝ))
    refine hz.trans ?_
    unfold budget
    push_cast
    have hs := floorSize_ge hk
    unfold floorSize at hc hs
    linarith
  exact_mod_cast he

end Moment

#print axioms Moment.spanLog_ge
#print axioms Moment.floorSize_ge
#print axioms Moment.height_log
#print axioms Moment.factor_gate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {K N : ℕ} {A : ℝ}

def sharpQ (A : ℝ) (K : ℕ) := A*(K:ℝ)^2

theorem sharpQ_ge (hk : 1 ≤ K) (hA : 10^26 ≤ A) :
    A ≤ sharpQ A K ∧ 32 ≤ sharpQ A K := by
  have hh : A ≤ sharpQ A K :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by exact_mod_cast hk : (1:ℝ) ≤ K))
  exact ⟨hh,by linarith⟩

theorem gain_gate (hk : 1 ≤ K) (hA : 10^26 ≤ A) (hn : 1 ≤ N)
    (hc : 10*A*floorSize K ≤ Real.log N) :
    8 ≤ (N:ℝ)^(2*(1/sharpQ A K)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have hq := (sharpQ_ge hk hA).2
  have hq0 : 0 < sharpQ A K := by linarith
  have hh : 10*sharpQ A K ≤ Real.log N := by
    refine le_trans ?_ hc
    rw [floorSize,← mul_assoc, mul_assoc 10 A]
    exact le_mul_of_one_le_right (by positivity) (spanLog_ge hk)
  rw [← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_rpow hp]
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hq0]
  linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8))
    hq0.le]

theorem uniform_osc :
    ∃ A : ℝ, 10^26 ≤ A ∧ ∀ K N : ℕ, 1 ≤ K → 1 ≤ N →
      10*A*floorSize K ≤ Real.log N → OscRange K (1/sharpQ A K) N := by
  obtain ⟨δ,hδ,_,h⟩ := osc_power baseOrder
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.1 h
  let A := max (10^26:ℝ) (max (1/δ) (L:ℝ))
  have hA : 10^26 ≤ A := le_max_left _ _
  have ha : 0 < A := by linarith
  refine ⟨A,hA,?_⟩
  intro K N hk hn hc a c haa hcc T ht hT
  have hs := floorSize_ge hk
  have hg : 10^26*floorSize K ≤ Real.log N :=
    (mul_le_mul_of_nonneg_right (by linarith : (10:ℝ)^26 ≤ 10*A) (by linarith)).trans hc
  rcases le_or_gt |T| ((N:ℝ)^baseOrder) with ht'|ht'
  · have h1 : (L:ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 1/δ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
    have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    have hl : L ≤ N := by
      have he := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn1)
      have hh := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 10*A) hs
      exact_mod_cast (show (L:ℝ) ≤ N by linarith)
    have hq := (sharpQ_ge hk hA).1
    have hd : 1/sharpQ A K ≤ δ := by
      rw [div_le_iff₀ (ha.trans_le hq)]
      rw [div_le_iff₀ hδ] at h2
      exact h2.trans ((mul_le_mul_of_nonneg_right hq hδ.le).trans_eq (mul_comm _ _))
    exact (hL N hl a c haa hcc T ht ht').trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨M,_,h1,h2⟩ := root_scale (by decide : 1 ≤ 4) hn
  have hm := factor_gate hk hn hg h2.le
  exact high_sum hm.2 hm.1 h1 h2.le ht' hT haa hcc (by linarith : 10^20 ≤ A)
    (sharpQ_ge hk hA).2 (gain_gate hk hA hn hc)

#check uniform_osc

end Moment

#print axioms Moment.sharpQ_ge
#print axioms Moment.gain_gate
#print axioms Moment.uniform_osc
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {A D z : ℝ} {K : ℕ}

theorem log_sharpQ (hk : 1 ≤ K) (hA : 10^26 ≤ A) (hd : 0 < D) (hz : 0 < z)
    (he : z ≤ D*sharpQ A K) :
    Real.log z ≤ (D*A+2)*spanLog K := by
  have ha : 0 < A := by linarith
  have hh := Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ K)
  refine (Real.log_le_log hz he).trans ?_
  rw [sharpQ,← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow,spanLog]
  norm_num
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < D*A),
    mul_nonneg (mul_pos hd ha).le hh]

def tariff (A : ℝ) := 900*logMax 0 + 1500*((38+1/Real.log 2)*A+5)*A

theorem sharp_price (hk : 1 ≤ K) (hA : 10^26 ≤ A)
    (G : ThinStrip K) (hr : G.r = 1/sharpQ A K) (ha : G.A = stripCoeff (1/sharpQ A K)) :
    G.fixedCost ≤ tariff A * floorSize K := by
  have hq : 1 ≤ sharpQ A K := by linarith [(sharpQ_ge hk hA).2]
  have hp := zero_lt_one.trans_le hq
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm := dirMajor_near_one G.hr (by linarith [G.hr'])
  have he : dirMajor (1+G.r) ≤ 28*sharpQ A K := by
    rw [hr,← mul_div_assoc,mul_one,div_le_iff₀ hp] at hm
    rwa [hr]
  have hx := log_sharpQ hk hA (by positivity : 0 < 10+1/Real.log 2) (zero_lt_one.trans_le G.hA)
    (ha.le.trans (price_coeff hq))
  have hy := log_sharpQ hk hA (by norm_num : (0:ℝ)<28) (dirMajor_pos _) he
  have hc : G.cost ≤ ((38+1/Real.log 2)*A+5)*spanLog K := by
    unfold ThinStrip.cost
    linarith only [hx,hy,spanLog_ge hk]
  have h0 := zero_lt_one.trans_le (logMax_one le_rfl)
  have hs := le_mul_of_one_le_right h0.le (floorSize_ge hk)
  unfold ThinStrip.fixedCost tariff
  rw [hr,div_div_eq_mul_div,div_one]
  have ht := mul_le_mul_of_nonneg_right hc hp.le
  unfold sharpQ at ht ⊢
  unfold floorSize at hs ⊢
  linarith only [ht,hs]

end Moment

#print axioms Moment.log_sharpQ
#print axioms Moment.sharp_price
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {K : ℕ} {U T : ℝ}

def rung (U : ℝ) (K : ℕ) := U*K*floorSize K
def startHeight (U : ℝ) (K : ℕ) := Real.exp (rung U K)

theorem floorSize_double (hk : 1 ≤ K) :
    4*floorSize K ≤ floorSize (2*K) ∧ floorSize (2*K) ≤ 8*floorSize K := by
  have hl := Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ K)
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold floorSize spanLog
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  constructor
  · linarith only [mul_nonneg (sq_nonneg (K:ℝ)) h0]
  · linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (K:ℝ)),
      mul_nonneg (sq_nonneg (K:ℝ)) hl]

theorem rung_ge (hk : 1 ≤ K) (hu : 1 ≤ U) : U ≤ rung U K := by
  have h0 : 0 < U := by linarith
  exact (le_mul_of_one_le_right h0.le (by exact_mod_cast hk : 1 ≤ (K:ℝ))).trans
    (le_mul_of_one_le_right (by positivity) (floorSize_ge hk))

theorem rung_double (hk : 1 ≤ K) (hu : 1 ≤ U) :
    8*rung U K ≤ rung U (2*K) ∧ rung U (2*K) ≤ 16*rung U K := by
  have h := floorSize_double hk
  have h0 : 0 ≤ U*(K:ℝ) := by positivity
  unfold rung
  rw [Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 h0,
    mul_le_mul_of_nonneg_left h.2 h0]

theorem logSize_tight (ht : 1 ≤ T) : logSize T ≤ logSize 1 + 2*Real.log T := by
  have h0 := zero_lt_one.trans_le ht
  have hd := dirMajor_pos 2
  have hh := Real.log_le_log (by positivity : 0 < 1+2*(T+1))
    (by linarith : 1+2*(T+1) ≤ (1+2*(1+1))*T)
  rw [Real.log_mul (by norm_num) h0.ne'] at hh
  unfold logSize logMax diskMax
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  conv_rhs => rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num at hh ⊢
  linarith

theorem rung_log (hk : 1 ≤ K) (hu : 1 ≤ U) {t : ℝ} (ht : startHeight U K ≤ t) :
    rung U K ≤ logSize t := by
  have h1 : 1 ≤ t := (Real.one_le_exp (by linarith [rung_ge hk hu] : 0 ≤ rung U K)).trans ht
  have h2 := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at h2
  exact h2.trans (logSize_dom h1)

theorem rung_width (hk : 1 ≤ K) (hu : 1 ≤ U) (hL : logSize 1 ≤ U)
    (ht : startHeight U (2*K) ≤ T) :
    width (phaseWidth*(↑(2*K):ℝ)) T ≤ width (phaseWidth*K) (startHeight U K) := by
  have h1 : 1 ≤ 2*K := by omega
  have h0 : 0 < T := (Real.exp_pos _).trans_le ht
  have hl : 0 < startHeight U K := Real.exp_pos _
  have hh := rung_ge hk hu
  have hp : 1 ≤ startHeight U K := Real.one_le_exp (by linarith)
  have hs := logSize_tight hp
  unfold startHeight at hs
  rw [Real.log_exp] at hs
  have he : 2*logSize (startHeight U K) ≤ logSize T := by
    unfold startHeight
    linarith [(rung_double hk hu).1,rung_log h1 hu ht]
  rw [width,width,div_le_div_iff₀ (by linarith [logSize_one h0.le]) (by linarith [logSize_one hl.le]),
    Nat.cast_mul,Nat.cast_ofNat]
  have hp0 := phaseWidth_pos
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ phaseWidth*(K:ℝ))]

end Moment

#print axioms Moment.floorSize_double
#print axioms Moment.rung_ge
#print axioms Moment.rung_double
#print axioms Moment.logSize_tight
#print axioms Moment.rung_log
#print axioms Moment.rung_width
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Complex

namespace Moment

variable {K : ℕ} {A U T : ℝ}

theorem double_gate (hk : 1 ≤ K) (ha : 10^26 ≤ A) (hu : 160*A ≤ U)
    {N : ℕ} (ht : startHeight U K ≤ (N:ℝ)^(2*K)) :
    10*A*floorSize (2*K) ≤ Real.log N := by
  have h0 : 0 < A := by linarith
  have hp : 0 < (K:ℝ) := by positivity
  have hs : 0 < floorSize K := zero_lt_one.trans_le (floorSize_ge hk)
  have hh := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp,Real.log_pow,rung,Nat.cast_mul,Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(K:ℝ))
  refine le_trans ?_ hh
  calc
    _ ≤ 2*(K:ℝ)*(10*A*(8*floorSize K)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (floorSize_double hk).2 (by positivity)) (by positivity)
    _ = 160*A*K*floorSize K := by ring
    _ ≤ _ := by gcongr

def Permits (U A : ℝ) : Prop :=
  1 ≤ U ∧ logSize 1 ≤ U ∧ 160*A ≤ U ∧ 8*(phaseWidth*A) < U ∧
    phaseWidth*tariff A < gapMargin/2*U

theorem strip_next (hk : 1 ≤ K) (ha : 10^26 ≤ A) (hu : Permits U A)
    (ho : ∀ K N : ℕ, 1 ≤ K → 1 ≤ N →
      10*A*floorSize K ≤ Real.log N → OscRange K (1/sharpQ A K) N) :
    ∃ G : ThinStrip (2*K), G.r = 1/sharpQ A (2*K) ∧
      G.A = stripCoeff (1/sharpQ A (2*K)) ∧ G.B = startHeight U K := by
  have hk' : 1 ≤ 2*K := by omega
  have hp := (sharpQ_ge hk' ha).2
  have h0 : 0 < sharpQ A (2*K) := by linarith
  refine build_thin_strip hk' (by positivity) ?_ ?_ ?_
  · rw [div_lt_div_iff₀ h0 (by norm_num)]
    linarith
  · exact Real.one_le_exp (by linarith [hu.1,rung_ge hk hu.1] : 0 ≤ rung U K)
  · intro N hn ht
    exact ho _ _ hk' hn (double_gate hk ha hu.2.2.1 ht)

theorem bridge_high {c : ℝ} (G : ThinStrip K) (hc : 0 < c) (hT : 0 ≤ T)
    (hr : width c T < G.r/8)
    (hu : width c T * G.fixedCost + 1500*c/K < gapMargin)
    (lo : ∀ s : ℂ, |s.im| ≤ G.B+1 → 1-width c T/8 ≤ s.re → regularZeta s ≠ 0) :
    WideAt c T := by
  have hG := G.hr
  have ha0 : width c T < 1/8 := by linarith [G.hr']
  have ha := width_pos hT hc
  refine ⟨ha0,fun s hs hb => ?_⟩
  by_cases hh : |s.im| ≤ G.B+1
  · exact lo s hh hb
  by_cases hs1 : 1 ≤ s.re
  · exact regularZeta_ne_line hs1
  intro hz
  have he : line s.re s.im = s := Complex.ext (line_re _ _) (line_im _ _)
  have h0 : 0 < s.re := by linarith
  have hne : s ≠ 1 := by intro e;rw [e,one_re] at hs1;exact hs1 le_rfl
  rw [regularZeta_eq (ne_zero_of_re_pos h0) hne] at hz
  have hz' : riemannZeta (line s.re s.im) = 0 := by
    rw [he]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hma := G.margin (lt_of_not_ge hh).le hs hT ha ha0
    ((div_lt_iff₀ hG).mpr (by linarith)) hb (le_of_not_ge hs1) hz'
  rw [show width c T * logSize T = c from
    div_mul_cancel₀ _ (zero_lt_one.trans_le (logSize_one hT)).ne'] at hma
  exact (not_lt.mpr hma) hu

end Moment

#print axioms Moment.double_gate
#print axioms Moment.strip_next
#print axioms Moment.bridge_high
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {K : ℕ} {A U T : ℝ}

theorem narrow (hk : 1 ≤ K) (ha : 10^26 ≤ A) (hu : Permits U A)
    (ht : startHeight U K ≤ T) :
    width (phaseWidth*K) T < (1/sharpQ A K)/8 := by
  have h0 : 0 < T := (Real.exp_pos _).trans_le ht
  have hq : 0 < sharpQ A K := by linarith [(sharpQ_ge hk ha).2]
  have hl := rung_log hk hu.1 ht
  have hs := zero_lt_one.trans_le (logSize_one h0.le)
  have he : 0 < (K:ℝ)*(K:ℝ)^2 := by positivity
  rw [width,div_div]
  have h8 := hu.2.2.2.1
  refine (div_lt_iff₀ hs).mpr ?_
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)]
  calc
    _ = 8*(phaseWidth*A)*((K:ℝ)*(K:ℝ)^2) := by unfold sharpQ;ring
    _ < U*((K:ℝ)*(K:ℝ)^2) := mul_lt_mul_of_pos_right h8 he
    _ ≤ rung U K := by
      rw [rung,floorSize,← mul_assoc U,← mul_assoc (U*K)]
      exact le_mul_of_one_le_right (by have := hu.1;positivity) (spanLog_ge hk)
    _ ≤ _ := hl

theorem pay_margin (hk : 1 ≤ K) (ha : 10^26 ≤ A) (hu : Permits U A)
    (ht : startHeight U K ≤ T) (G : ThinStrip K) (hr : G.r = 1/sharpQ A K)
    (hA : G.A = stripCoeff (1/sharpQ A K)) :
    width (phaseWidth*K) T * G.fixedCost + 1500*(phaseWidth*K)/K < gapMargin := by
  have h0 : 0 < T := (Real.exp_pos _).trans_le ht
  have hl := rung_log hk hu.1 ht
  have hs := zero_lt_one.trans_le (logSize_one h0.le)
  have he := hu.2.2.2.2
  have hp := phaseWidth_pos
  have hS := zero_lt_one.trans_le (floorSize_ge hk)
  have hm := gapMargin_pos
  have hh : width (phaseWidth*K) T * G.fixedCost < gapMargin/2 := by
    rw [width,div_mul_eq_mul_div,div_lt_iff₀ hs]
    calc
      _ ≤ phaseWidth*K*(tariff A*floorSize K) :=
        mul_le_mul_of_nonneg_left (sharp_price hk ha G hr hA) (by positivity)
      _ = (phaseWidth*tariff A)*((K:ℝ)*floorSize K) := by ring
      _ < gapMargin/2*U*((K:ℝ)*floorSize K) := mul_lt_mul_of_pos_right he (by positivity)
      _ = gapMargin/2*rung U K := by unfold rung;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  rw [phase_remainder hk]
  linarith

theorem bridge_next (hk : 1 ≤ K) (ha : 10^26 ≤ A) (hu : Permits U A)
    (ho : ∀ K N : ℕ, 1 ≤ K → 1 ≤ N →
      10*A*floorSize K ≤ Real.log N → OscRange K (1/sharpQ A K) N)
    (hw : WideAt (phaseWidth*K) (startHeight U K)) (ht : startHeight U (2*K) ≤ T) :
    WideAt (phaseWidth*(↑(2*K):ℝ)) T := by
  obtain ⟨G,hr,hA,hB⟩ := strip_next hk ha hu ho
  have hk' : 1 ≤ 2*K := by omega
  have hp := phaseWidth_pos
  refine bridge_high G (by positivity) ((Real.exp_pos _).le.trans ht) ?_
    (pay_margin hk' ha hu ht G hr hA) ?_
  · rw [hr]
    exact narrow hk' ha hu ht
  · rw [hB]
    intro s hs hb
    exact hw.free s hs (by linarith [rung_width hk hu.1 hu.2.1 ht])

end Moment

#print axioms Moment.narrow
#print axioms Moment.pay_margin
#print axioms Moment.bridge_next
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter

namespace Moment

theorem bridge_start (A L : ℝ) :
    ∃ U : ℝ, Permits U A ∧ L ≤ startHeight U 1 := by
  have hg := half_pos gapMargin_pos
  obtain ⟨U,h1,h2,h3,h4,h5,h6⟩ : ∃ U : ℝ, 1 < U ∧ logSize 1 < U ∧ 160*A < U ∧
      8*(phaseWidth*A) < U ∧ (phaseWidth*tariff A)/(gapMargin/2) < U ∧ L < U := by
    have ht : ∀ᶠ U : ℝ in Filter.atTop, 1 < U ∧ logSize 1 < U ∧ 160*A < U ∧
        8*(phaseWidth*A) < U ∧ (phaseWidth*tariff A)/(gapMargin/2) < U ∧ L < U := by
      filter_upwards [Filter.eventually_gt_atTop (1:ℝ),Filter.eventually_gt_atTop (logSize 1),
        Filter.eventually_gt_atTop (160*A),Filter.eventually_gt_atTop (8*(phaseWidth*A)),
        Filter.eventually_gt_atTop ((phaseWidth*tariff A)/(gapMargin/2)),
        Filter.eventually_gt_atTop L] with U ha hb hc hd he hf
      exact ⟨ha,hb,hc,hd,he,hf⟩
    exact ht.exists
  refine ⟨U,⟨h1.le,h2.le,h3.le,h4,?_⟩,?_⟩
  · rw [div_lt_iff₀ hg] at h5
    rwa [mul_comm (gapMargin/2)]
  · unfold startHeight
    exact h6.le.trans ((rung_ge le_rfl h1.le).trans (by linarith [Real.add_one_le_exp (rung U 1)]))

theorem sharp_bands :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ n : ℕ, ∀ T : ℝ, startHeight U (2^n) ≤ T →
      WideAt (phaseWidth*(↑(2^n:ℕ):ℝ)) T := by
  obtain ⟨A,ha,ho⟩ := uniform_osc
  obtain ⟨W⟩ := arbitrary_band phaseWidth_pos
  obtain ⟨U,hu,hL⟩ := bridge_start A W.L
  refine ⟨U,hu.1,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_one,mul_one]
    exact fun _ ht => W.valid _ (hL.trans ht)
  | succ n ih =>
    rw [pow_succ']
    exact fun _ ht => bridge_next (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) ha hu ho (ih _ le_rfl) ht

#check sharp_bands

end Moment

#print axioms Moment.bridge_start
#print axioms Moment.sharp_bands
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {K : ℕ} {x U : ℝ}

theorem rung_nat (hk : 1 ≤ K) (hu : 1 ≤ U) : (K:ℝ) ≤ rung U K := by
  have hp := zero_lt_one.trans_le hu
  exact (le_mul_of_one_le_left (Nat.cast_nonneg K) hu).trans
    (le_mul_of_one_le_right (by positivity) (floorSize_ge hk))

theorem rung_exists (hu : 1 ≤ U) (hx : U ≤ x) :
    ∃ n : ℕ, rung U (2^n) ≤ x ∧ x < rung U (2*(2^n)) := by
  have he : ∃ k : ℕ, x < rung U (2^k) := by
    obtain ⟨k,_,hh⟩ := exists_nat_pow_near (hu.trans hx) (by norm_num : (1:ℝ) < 2)
    refine ⟨k+1,lt_of_lt_of_le ?_ (rung_nat (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) hu)⟩
    simpa using hh
  have hn := Nat.find_spec he
  cases e : Nat.find he with
  | zero =>
    rw [e,pow_zero] at hn
    simp [rung,floorSize,spanLog] at hn
    exact False.elim (hn.not_ge hx)
  | succ n =>
    rw [e,pow_succ'] at hn
    exact ⟨n,le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega)),hn⟩

theorem select_scale (hu : 1 ≤ U) (hx : U ≤ Real.log x) :
    ∃ n : ℕ, 1 ≤ (2:ℕ)^n ∧ rung U (2^n) ≤ Real.log x ∧
      Real.log x ≤ 16*U*(↑((2:ℕ)^n):ℝ)^3*(1+Real.log (Real.log x)) := by
  obtain ⟨n,ha,hb⟩ := rung_exists hu hx
  have hk : 1 ≤ (2:ℕ)^n := one_le_pow₀ (by decide)
  have hp := zero_lt_one.trans_le hu
  have ht := (rung_nat hk hu).trans ha
  have hh := Real.log_le_log (by positivity : (0:ℝ) < ↑((2:ℕ)^n)) ht
  refine ⟨n,hk,ha,(hb.le.trans (rung_double hk hu).2).trans ?_⟩
  rw [rung,floorSize,spanLog]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity :
    (0:ℝ) ≤ 16*U*(↑((2:ℕ)^n):ℝ)^3)]

end Moment

#print axioms Moment.rung_nat
#print axioms Moment.rung_exists
#print axioms Moment.select_scale
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {x U y z : ℝ} {K : ℕ}

def scale (x : ℝ) := ((Real.log x)^2 * Real.log (Real.log x))^(1/3:ℝ)

theorem scale_pos (hh : 1 ≤ Real.log x) (hl : 1 ≤ Real.log (Real.log x)) :
    0 < scale x := by
  unfold scale
  positivity

theorem scale_cube (hl : 1 ≤ Real.log (Real.log x)) :
    scale x ^ 3 = (Real.log x)^2 * Real.log (Real.log x) := by
  rw [scale,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem cube_ineq (hu : 1 ≤ U) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hh : y ≤ 16*U*(K:ℝ)^3*(1+z)) :
    (1+y)^3 ≤ (64*U*K)^3 * (y^2*z) := by
  have hp := zero_lt_one.trans_le hu
  have h1 : y ≤ 32*U*(K:ℝ)^3*z := by
    linarith only [hh,mul_le_mul_of_nonneg_left hz
      (by positivity : (0:ℝ) ≤ 16*U*(K:ℝ)^3)]
  calc
    _ ≤ (2*y)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (8*y^2)*y := by ring
    _ ≤ (8*y^2)*(32*U*(K:ℝ)^3*z) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 256*U*((K:ℝ)^3*y^2*z) := by ring
    _ ≤ 64^3*U^3*((K:ℝ)^3*y^2*z) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [le_self_pow₀ hu (by decide : (3:ℕ) ≠ 0)]
    _ = _ := by ring

theorem scale_ineq (hu : 1 ≤ U) (hy : 1 ≤ Real.log x)
    (hz : 1 ≤ Real.log (Real.log x))
    (hh : Real.log x ≤ 16*U*(K:ℝ)^3*(1+Real.log (Real.log x))) :
    1+Real.log x ≤ 64*U*K*scale x := by
  have h := cube_ineq hu hy hz hh
  have hp := scale_pos hy hz
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rwa [mul_pow,scale_cube hz]

def uniformRate (U : ℝ) := logRateConst phaseWidth / (64*U)

theorem rate_ineq (hu : 1 ≤ U) (hx : 1 ≤ x) (hy : 1 ≤ Real.log x)
    (hz : 1 ≤ Real.log (Real.log x))
    (hh : Real.log x ≤ 16*U*(K:ℝ)^3*(1+Real.log (Real.log x))) :
    uniformRate U*x/scale x ≤ logRateConst (phaseWidth*K)*x/(1+Real.log x) := by
  have h := scale_ineq hu hy hz hh
  have hp := scale_pos hy hz
  have hc := logRateConst_pos phaseWidth_pos
  have he : logRateConst (phaseWidth*K) = logRateConst phaseWidth*K := by
    unfold logRateConst
    ring
  rw [he,uniformRate,div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ logRateConst phaseWidth*x)]

end Moment

#print axioms Moment.scale_pos
#print axioms Moment.scale_cube
#print axioms Moment.cube_ineq
#print axioms Moment.scale_ineq
#print axioms Moment.rate_ineq
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Filter Moment

theorem dyadic_power_rate :
    ∃ k : ℝ, 0 < k ∧ ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H, ∀ N : ℕ, 2^h ≤ N →
      |(D h N : ℝ) / (B h N : ℝ)| ≤
        Real.exp (-(k*h/(((Real.log h)^2 * Real.log (Real.log h))^(1/3:ℝ)))) := by
  obtain ⟨U,hu,hw⟩ := sharp_bands
  obtain ⟨R,hR⟩ := eventually_atTop.1 uniform_rows
  have hr : Tendsto (fun h : ℕ => Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨P,hP⟩ := eventually_atTop.1 ((hr.eventually_ge_atTop U).and
    ((Real.tendsto_log_atTop.comp hr).eventually_ge_atTop 1))
  have hp := logRateConst_pos phaseWidth_pos
  refine ⟨uniformRate U,by unfold uniformRate;positivity,max 1 (max R P),by omega,?_⟩
  intro h hh N hN
  have hx : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have ht : 0 < (h:ℝ) := zero_lt_one.trans_le hx
  obtain ⟨hy,hz⟩ := hP h (by omega)
  obtain ⟨n,hk,hl,he⟩ := select_scale hu (x := (h:ℝ)) hy
  let K := (2:ℕ)^n
  let W : Band (phaseWidth*K) := ⟨startHeight U K,(Real.exp_pos _).le,hw n⟩
  have hc : phaseWidth ≤ phaseWidth*K :=
    le_mul_of_one_le_right phaseWidth_pos.le (by exact_mod_cast hk)
  have ha : W.L ≤ (h:ℝ) := (Real.le_log_iff_exp_le ht).mp hl
  exact (hR h (by omega) _ hc W ha N hN).trans
    (Real.exp_le_exp.mpr (neg_le_neg (rate_ineq hu hx (hu.trans hy) hz he)))

#check dyadic_power_rate

#print axioms dyadic_power_rate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset
open scoped ComplexConjugate

namespace Moment

variable {r s m h C : ℕ} {k : ℝ}

theorem exponent_integer (hC : Real.log 2 ≤ k*C) (hk : 0 < k)
    (hh : 1 ≤ Real.log h) (hl : 1 ≤ Real.log (Real.log h))
    (hm : scale h ≤ m) :
    (2:ℝ)^h * Real.exp (-(k*h/scale h))^(C*m) ≤ 1 := by
  have hp := scale_pos hh hl
  have h1 : Real.log 2*scale h ≤ k*C*m :=
    (mul_le_mul_of_nonneg_right hC hp.le).trans
      (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← Real.log_le_log_iff (by positivity) (by norm_num),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,Real.log_one,Nat.cast_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) h),h1]

theorem power_log_le (hh : 1 ≤ Real.log h) (hr : h ≤ 2^r) : Real.log h ≤ r := by
  have h0 : 0 < (h:ℝ) := by
    by_contra! hn
    rw [show (h:ℝ)=0 by linarith [Nat.cast_nonneg (α := ℝ) h],Real.log_zero] at hh
    linarith
  have ht := Real.log_le_log h0 (show (h:ℝ) ≤ (2:ℝ)^r by exact_mod_cast hr)
  rw [Real.log_pow] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem scale_integer (hh : 1 ≤ Real.log h) (hl : 1 ≤ Real.log (Real.log h))
    (hr : h ≤ 2^r) (hs : r ≤ 2^s) (hm : r^2*s ≤ m^3) : scale h ≤ m := by
  have ha := power_log_le hh hr
  have hb : Real.log (Real.log h) ≤ s := by
    have ht := Real.log_le_log (zero_lt_one.trans_le hh)
      (ha.trans (by exact_mod_cast hs : (r:ℝ) ≤ (2:ℝ)^s))
    rw [Real.log_pow] at ht
    exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  apply (pow_le_pow_iff_left₀ (scale_pos hh hl).le (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [scale_cube hl]
  refine le_trans ?_ (by exact_mod_cast hm : (r:ℝ)^2*s ≤ (m:ℝ)^3)
  gcongr

end Moment

#print axioms Moment.exponent_integer
#print axioms Moment.power_log_le
#print axioms Moment.scale_integer
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Filter Moment

theorem dyadic_cubic_integer_rate :
    ∃ C H : ℕ, 1 ≤ C ∧ 1 ≤ H ∧ ∀ h ≥ H, ∀ r s m : ℕ, h ≤ 2^r → r ≤ 2^s →
      r^2*s ≤ m^3 → ∀ N : ℕ, 2^h ≤ N →
        (2:ℤ)^h * |D h N|^(C*m) ≤ (B h N)^(C*m) := by
  obtain ⟨k,hk,H,hH,hb⟩ := dyadic_power_rate
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.log 2 / k)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 < C := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hC)
  have hr : Tendsto (fun h : ℕ => Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hr.eventually_ge_atTop 1).and
    ((Real.tendsto_log_atTop.comp hr).eventually_ge_atTop 1))
  refine ⟨C,max H M,hc,by omega,?_⟩
  intro h hh r s m hu hv hw N hN
  have h' := hb h (by omega) N hN
  have h0 : 0 < N := (by positivity : 0 < 2^h).trans_le hN
  have hp : 0 < (B h N:ℝ) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [B_cast]
    exact baseRow_pos _ _
  obtain ⟨hl,hll⟩ := hM h (by omega)
  have hg : Real.log 2 ≤ k*C := ((div_lt_iff₀ hk).mp hC).le.trans_eq (mul_comm _ _)
  have he := exponent_integer hg hk hl hll (scale_integer hl hll hu hv hw)
  have hd := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h' (C*m))
    (by positivity : (0:ℝ) ≤ 2^h)).trans he
  rw [abs_div,abs_of_pos hp,div_pow,← mul_div_assoc,div_le_one (by positivity)] at hd
  exact_mod_cast hd

#check dyadic_cubic_integer_rate

#print axioms dyadic_cubic_integer_rate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric
open scoped Topology ComplexOrder

namespace PrimeGate

theorem radial {c z : ℂ} {r : ℝ} {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball c r))
    (hp : ∀ n : ℕ, 0 ≤ iteratedDeriv n F c)
    (hz : z ∈ ball c r) : ‖F z‖ ≤ ‖F (c + (dist z c : ℂ))‖ := by
  have ht : c + (dist z c : ℂ) ∈ ball c r := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using hz
  apply le_trans _ (Complex.re_le_norm _)
  refine (hasSum_taylorSeries_on_ball hd hz).norm_le_of_bounded
    (Complex.hasSum_re (hasSum_taylorSeries_on_ball hd ht)) ?_
  intro n
  simp only [smul_eq_mul, norm_mul, norm_inv, norm_natCast, norm_pow,
    add_sub_cancel_left, dist_eq_norm]
  conv_rhs => rw [eq_coe_norm_of_nonneg (hp n)]
  simp only [← ofReal_natCast, ← ofReal_inv, ← ofReal_pow, ← ofReal_mul, ofReal_re]
  exact le_rfl

theorem log_pole {c z : ℂ} {r : ℝ} {G : ℂ → ℂ}
    (hr : 0 < r) (hz : dist z c = r)
    (ha : AnalyticAt ℂ G z) (h0 : G z = 0)
    (hn : ∀ w ∈ ball c r, G w ≠ 0) :
    Tendsto (fun w => ‖logDeriv G w‖) (𝓝[ball c r] z) atTop := by
  have hm : 𝓝[ball c r] z ≤ 𝓝[≠] z := by
    refine nhdsWithin_mono z ?_
    intro w hw
    show w ≠ z
    rintro rfl
    exact (mem_ball.mp hw).ne hz
  have hl : z ∈ closure (ball c r) := by
    rw [closure_ball c hr.ne', mem_closedBall]
    exact hz.le
  have : (𝓝[ball c r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hl
  have hv : meromorphicOrderAt G z ≠ ⊤ := by
    intro h
    have e := (meromorphicOrderAt_eq_top_iff.mp h).filter_mono hm
    obtain ⟨w, hw, h'⟩ := (eventually_mem_nhdsWithin.and e).exists
    exact hn w hw h'
  have hpos : 0 < meromorphicOrderAt G z := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt]
    simpa only [h0] using ha.continuousAt.continuousWithinAt (s := {z}ᶜ) |>.tendsto
  have hneg : meromorphicOrderAt (logDeriv G) z < 0 := by
    rw [meromorphicOrderAt_logDeriv_eq_neg_one ha.meromorphicAt hpos.ne' hv]
    exact WithTop.coe_lt_coe.mpr (show (-1:ℤ) < 0 by norm_num)
  apply Tendsto.mono_left _ hm
  exact tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)

end PrimeGate

#print axioms PrimeGate.radial
#print axioms PrimeGate.log_pole
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric
open scoped Topology ComplexOrder

namespace PrimeGate

theorem protected_boundary {c z : ℂ} {r : ℝ} {G F A B : ℂ → ℂ}
    (hr : 0 < r) (hz : dist z c = r)
    (ha : AnalyticAt ℂ G z) (hn : ∀ w ∈ ball c r, G w ≠ 0)
    (hd : DifferentiableOn ℂ F (ball c r))
    (hp : ∀ n : ℕ, 0 ≤ iteratedDeriv n F c)
    (hc : ContinuousAt F (c + (r:ℂ)))
    (hA : ContinuousAt A z) (hB : ContinuousAt B z)
    (he : ∀ w ∈ ball c r, logDeriv G w = A w * F w + B w) :
    G z ≠ 0 := by
  intro h0
  have hl : z ∈ closure (ball c r) := by
    rw [closure_ball c hr.ne', mem_closedBall]
    exact hz.le
  have : (𝓝[ball c r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hl
  have hh : ContinuousAt (fun w => ‖A w‖ * ‖F (c + (dist w c : ℂ))‖ + ‖B w‖) z := by
    rw [← hz] at hc
    exact (hA.norm.mul (hc.comp (f := fun w => c + (dist w c : ℂ)) (by fun_prop)).norm).add hB.norm
  have hh' := hh.eventually (gt_mem_nhds (lt_add_one _))
  have hg := (log_pole hr hz ha h0 hn).eventually (eventually_ge_atTop
    (‖A z‖ * ‖F (c + (dist z c : ℂ))‖ + ‖B z‖ + 1))
  obtain ⟨w, hw, hw₁, hw₂⟩ :=
    (eventually_mem_nhdsWithin.and (hg.and (hh'.filter_mono nhdsWithin_le_nhds))).exists
  apply hw₂.not_ge
  refine hw₁.trans ?_
  rw [he w hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (radial hd hp hw) (norm_nonneg _)) le_rfl

theorem free_disk {c : ℂ} {r : ℝ} {G F A B : ℂ → ℂ}
    (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ G z)
    (hd : ∀ z ∈ closedBall c r, G z ≠ 0 → DifferentiableAt ℂ F z)
    (hp : ∀ n : ℕ, 0 ≤ iteratedDeriv n F c)
    (hA : ∀ z ∈ closedBall c r, ContinuousAt A z)
    (hB : ∀ z ∈ closedBall c r, ContinuousAt B z)
    (he : ∀ w ∈ closedBall c r, G w ≠ 0 → logDeriv G w = A w * F w + B w)
    (ht : ∀ t : ℝ, 0 ≤ t → t ≤ r → G (c + (t:ℂ)) ≠ 0) :
    ∀ w ∈ closedBall c r, G w ≠ 0 := by
  intro w hw h0
  have : CompactSpace (closedBall c r) := isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  have hh : Continuous (fun u : closedBall c r => G u.val) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn G (closedBall c r) from
      fun v hv => (ha v hv).continuousAt.continuousWithinAt)
  have hk : IsCompact {u : closedBall c r | G u.val = 0} :=
    (isClosed_eq hh continuous_const).isCompact
  obtain ⟨u, hu, hu'⟩ := hk.exists_isMinOn ⟨⟨w,hw⟩,h0⟩
    (show ContinuousOn (fun v : closedBall c r => dist v.val c) _ from
       (continuous_subtype_val.dist continuous_const).continuousOn)
  let d := dist u.val c
  have hl : d ≤ r := mem_closedBall.mp u.property
  have hpos : 0 < d := by
    apply dist_pos.mpr
    intro eq
    have hdc : 0 ≤ d := dist_nonneg
    have hnc : G c ≠ 0 := by simpa using ht 0 le_rfl (hdc.trans hl)
    exact hnc ((congrArg G eq).symm.trans hu)
  have hn : ∀ v ∈ ball c d, G v ≠ 0 := by
    intro v hv hv'
    have hv'' : v ∈ closedBall c r := mem_closedBall.mpr ((mem_ball.mp hv).le.trans hl)
    have hvz : (⟨v,hv''⟩ : closedBall c r) ∈ {u : closedBall c r | G u.val = 0} := hv'
    exact (mem_ball.mp hv).not_ge (hu' hvz)
  have hb : ball c d ⊆ closedBall c r :=
    fun v hv => mem_closedBall.mpr ((mem_ball.mp hv).le.trans hl)
  have hm : c + (d:ℂ) ∈ closedBall c r := by
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_of_pos hpos] using hl
  exact protected_boundary hpos rfl (ha u.val u.property) hn
    (fun v hv => (hd v (hb hv) (hn v hv)).differentiableWithinAt) hp
    (hd _ hm (ht d hpos.le hl)).continuousAt (hA _ u.property) (hB _ u.property)
    (fun v hv => he v (hb hv) (hn v hv)) hu

end PrimeGate

#print axioms PrimeGate.protected_boundary
#print axioms PrimeGate.free_disk
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory
open scoped Topology ComplexOrder

namespace PrimeGate

theorem zero_start {g : ℝ → ℂ} (hg : ∀ x : ℝ, 0 < x → x ≤ 1 → g x = 0) (b : ℝ) :
    g =O[𝓝[>] 0] (fun x => x ^ (-b)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)), self_mem_nhdsWithin]
    with x hx hx'
  rw [hg x hx' (le_of_lt hx), norm_zero, one_mul]
  exact norm_nonneg _

theorem mellin_positive {c a : ℝ} (hc : c < a) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, 0 < x → x ≤ 1 → g x = 0) (hp : ∀ x : ℝ, 1 < x → 0 ≤ g x)
    (hd : ContinuousOn g (Ioi 0))
    (ho : g =O[atTop] (fun x => x ^ (-a))) (n : ℕ) :
    0 ≤ iteratedDeriv n (mellin g) (c:ℂ) := by
  induction n generalizing a g with
  | zero =>
    rw [iteratedDeriv_zero, mellin]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
    change 0 ≤ (x:ℂ)^((c:ℂ)-1) • g x
    by_cases h : 1 < x
    · rw [smul_eq_mul, show (c:ℂ)-1 = ((c-1:ℝ):ℂ) by simp, ← ofReal_cpow (by linarith : 0 ≤ x)]
      exact mul_nonneg (zero_le_real.mpr (Real.rpow_nonneg (by linarith) _)) (hp x h)
    · simp [hg x hx (not_lt.mp h)]
  | succ n ih =>
    obtain ⟨t, hct, hta⟩ := exists_between hc
    let h := fun x : ℝ => Real.log x • g x
    have he : deriv (mellin g) =ᶠ[𝓝 (c:ℂ)] mellin h := by
      have e : ∀ᶠ z : ℂ in 𝓝 (c:ℂ), z.re < a :=
        (isOpen_lt continuous_re continuous_const).mem_nhds hc
      filter_upwards [e] with z hz
      exact (mellin_hasDerivAt_of_isBigO_rpow (hd.locallyIntegrableOn measurableSet_Ioi) ho hz
        (zero_start hg (z.re-1)) (by linarith)).2.deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n]
    refine ih hct (g := h) ?_ ?_ ?_ (isBigO_rpow_top_log_smul hta ho)
    · intro x hx hx'
      simp [h, hg x hx hx']
    · intro x hx
      exact smul_nonneg (Real.log_nonneg hx.le) (hp x hx)
    · exact (Real.continuousOn_log.mono
        (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx)).smul hd

end PrimeGate

#print axioms PrimeGate.mellin_positive
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric
open scoped Topology ComplexOrder

namespace PrimeGate

theorem cover_left {z : ℂ} {b : ℝ} (hz : z.re < b) (a : ℝ) :
    ∃ c : ℝ, c < a ∧ c + dist z (c:ℂ) < b := by
  let q := (b^2 - (z.re * z.re + z.im * z.im)) / (2*(b-z.re))
  obtain ⟨c,hc⟩ := exists_lt (min a (min b q))
  obtain ⟨ha, h'⟩ := lt_min_iff.mp hc
  obtain ⟨hb, hq⟩ := lt_min_iff.mp h'
  have e := (lt_div_iff₀ (by linarith : 0 < 2*(b-z.re))).mp hq
  refine ⟨c,ha,?_⟩
  have h : dist z (c:ℂ) < b - c := by
    have hs : (dist z (c:ℂ))^2 < (b-c)^2 := by
      rw [dist_eq_norm, Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
      nlinarith only [e]
    nlinarith only [hb, hs]
  linarith

theorem free_left {a b : ℝ} {G F A B : ℂ → ℂ}
    (ha : ∀ z : ℂ, z.re < b → AnalyticAt ℂ G z)
    (hd : ∀ z : ℂ, z.re < b → G z ≠ 0 → DifferentiableAt ℂ F z)
    (hp : ∀ c : ℝ, c < a → ∀ n : ℕ, 0 ≤ iteratedDeriv n F (c:ℂ))
    (hA : ∀ z : ℂ, z.re < b → ContinuousAt A z)
    (hB : ∀ z : ℂ, z.re < b → ContinuousAt B z)
    (he : ∀ w : ℂ, w.re < b → G w ≠ 0 → logDeriv G w = A w * F w + B w)
    (ht : ∀ t : ℝ, t < b → G (t:ℂ) ≠ 0) :
    ∀ z : ℂ, z.re < b → G z ≠ 0 := by
  intro z hz
  obtain ⟨c,hc,hr⟩ := cover_left hz a
  have hm : ∀ w ∈ closedBall (c:ℂ) (dist z (c:ℂ)), w.re < b := by
    intro w hw
    have h := (re_le_norm (w - (c:ℂ))).trans (by
      simpa [dist_eq_norm] using mem_closedBall.mp hw : ‖w - (c:ℂ)‖ ≤ dist z (c:ℂ))
    rw [sub_re, ofReal_re] at h
    linarith
  refine free_disk (fun w hw => ha w (hm w hw)) (fun w hw => hd w (hm w hw))
    (hp c hc) (fun w hw => hA w (hm w hw)) (fun w hw => hB w (hm w hw))
    (fun w hw => he w (hm w hw)) ?_ z (mem_closedBall.mpr le_rfl)
  intro t _ ht'
  rw [← ofReal_add]
  exact ht _ (by linarith)

end PrimeGate

#print axioms PrimeGate.free_left
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric
open scoped Topology ComplexOrder

namespace PrimeGate

theorem real_free {x : ℝ} (hx : 1/2 < x) : regularZeta (x:ℂ) ≠ 0 := by
  rcases le_or_gt 1 x with h|h
  · exact regularZeta_ne_line h
  have h0 : 0 < x := by linarith
  have he : ‖((x:ℂ)-1) * fracMellin x‖ < 1 := by
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (fracMellin_bound (s := (x:ℂ)) hx.le)
      (norm_nonneg _)) ?_
    rw [show (x:ℂ)-1 = ((x-1:ℝ):ℂ) by simp, norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : x-1 < 0)]
    linarith
  rw [regularZeta_formula (s := (x:ℂ)) h0, mul_assoc, ← mul_one_sub]
  refine mul_ne_zero (ofReal_ne_zero.mpr h0.ne') (sub_ne_zero.mpr ?_)
  intro heq
  rw [← heq, norm_one] at he
  exact lt_irrefl _ he

def mirror (z : ℂ) := regularZeta (-z)

theorem mirror_analytic {z : ℂ} (hz : z.re < 0) : AnalyticAt ℂ mirror z := by
  have ho : IsOpen {w : ℂ | w.re < 0} := isOpen_lt continuous_re continuous_const
  have hd : DifferentiableOn ℂ mirror {w : ℂ | w.re < 0} := by
    intro w hw
    have h : -w ≠ 0 := ne_zero_of_re_pos (by rw [neg_re]; exact neg_pos.mpr hw)
    exact ((regularZeta_diff h).comp w differentiableAt_id.neg).differentiableWithinAt
  exact hd.analyticOnNhd ho z hz

theorem mirror_right {b : ℝ} (hb : 1/2 ≤ b)
    (h : ∀ z : ℂ, z.re < -b → mirror z ≠ 0) : RightFree b := by
  intro s hs
  rcases eq_or_ne s 1 with rfl|h1
  · exact riemannZeta_ne_zero_of_one_le_re (by simp)
  have he := h (-s) (by rw [neg_re]; linarith)
  rw [mirror, neg_neg, regularZeta_eq (ne_zero_of_re_pos (by linarith)) h1] at he
  exact right_ne_zero_of_mul he

end PrimeGate

#print axioms PrimeGate.real_free
#print axioms PrimeGate.mirror_right
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory
open scoped Topology ComplexOrder

namespace PrimeGate

def slope (z : ℂ) := z * (1-z)
def drift (b C : ℝ) (z : ℂ) := 1/2 + C*b*(1-z)/(-z-b)
def detector (b C : ℝ) (z : ℂ) := (logDeriv mirror z - drift b C z) / slope z

theorem slope_ne {z : ℂ} (hz : z.re < 0) : slope z ≠ 0 := by
  refine mul_ne_zero ?_ (sub_ne_zero.mpr ?_)
  · rintro rfl; simp at hz
  · rintro rfl; norm_num at hz

theorem drift_diff {b C : ℝ} {z : ℂ} (hz : z.re < -b) :
    DifferentiableAt ℂ (drift b C) z := by
  have hn : -z-(b:ℂ) ≠ 0 := by
    apply ne_zero_of_re_pos
    rw [sub_re, neg_re, ofReal_re]
    linarith
  unfold drift
  fun_prop (disch := assumption)

theorem detector_diff {b C : ℝ} (hb : 1/2 ≤ b) {z : ℂ} (hz : z.re < -b)
    (hn : mirror z ≠ 0) : DifferentiableAt ℂ (detector b C) z := by
  have h : z.re < 0 := by linarith
  have ha := mirror_analytic h
  have hl : DifferentiableAt ℂ (logDeriv mirror) z :=
    ha.deriv.differentiableAt.div ha.differentiableAt hn
  exact (hl.sub (drift_diff hz)).div (show DifferentiableAt ℂ slope z by
    unfold slope; fun_prop) (slope_ne h)

theorem right_of_detector {a b C : ℝ} (hb : 1/2 ≤ b)
    (hp : ∀ c : ℝ, c < a → ∀ n : ℕ, 0 ≤ iteratedDeriv n (detector b C) (c:ℂ)) :
    RightFree b := by
  apply mirror_right hb
  refine free_left (fun z hz => mirror_analytic (by linarith)) (fun z hz => detector_diff hb hz) hp
    (A := slope) (B := drift b C) (fun z _ => by unfold slope; fun_prop)
    (fun z hz => (drift_diff hz).continuousAt) ?_ ?_
  · intro w hw _
    rw [detector, mul_div_cancel₀ _ (slope_ne (by linarith : w.re < 0)), sub_add_cancel]
  · intro t ht
    rw [mirror, ← ofReal_neg]
    exact real_free (by linarith)

theorem right_of_mellin {a b C : ℝ} (hb : 1/2 ≤ b) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, 0 < x → x ≤ 1 → g x = 0) (hp : ∀ x : ℝ, 1 < x → 0 ≤ g x)
    (hd : ContinuousOn g (Ioi 0))
    (ho : g =O[atTop] (fun x => x ^ (-a)))
    (he : ∀ z : ℂ, z.re < a → detector b C z = mellin g z) :
    RightFree b := by
  refine right_of_detector (C := C) (a := a) hb ?_
  intro c hc n
  have e : ∀ᶠ z : ℂ in 𝓝 (c:ℂ), z.re < a :=
    (isOpen_lt continuous_re continuous_const).mem_nhds hc
  have ee : detector b C =ᶠ[𝓝 (c:ℂ)] mellin g := e.mono he
  rw [ee.iteratedDeriv_eq n]
  exact mellin_positive hc hg hp hd ho n

end PrimeGate

#print axioms PrimeGate.right_of_detector
#print axioms PrimeGate.right_of_mellin
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction
open scoped Topology ComplexOrder

namespace PrimeGate

def mark (n : ℕ) (t : ℝ) : ℂ := (vonMangoldt n : ℂ) * smoothCut 1 (n*t)
def marks (t : ℝ) : ℂ := ∑' n, mark n t

theorem mark_zero {n : ℕ} {t : ℝ} (ht : 1 ≤ n*t) : mark n t = 0 := by
  simp [mark, smoothCut, max_eq_right (sub_nonpos.mpr ht)]

theorem mark_pos (n : ℕ) (t : ℝ) : 0 ≤ mark n t := by
  rw [mark, smoothCut, pow_one]
  exact mul_nonneg (zero_le_real.mpr vonMangoldt_nonneg)
    (zero_le_real.mpr (le_max_right _ _))

theorem marks_pos (t : ℝ) : 0 ≤ marks t := tsum_nonneg fun n => mark_pos n t

theorem marks_zero {t : ℝ} (ht : 1 ≤ t) : marks t = 0 := by
  have e : ∀ n, mark n t = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl|hn
    · simp [mark]
    apply mark_zero
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) ht
  simp [marks, e]

theorem marks_truncate {N : ℕ} {t : ℝ} (ht : 0 < t) (hn : 1 ≤ (N:ℝ)*t) :
    marks t = ∑ n ∈ Finset.range N, mark n t := by
  apply tsum_eq_sum
  intro n h
  apply mark_zero
  have hi : N ≤ n := not_lt.mp (mt Finset.mem_range.mpr h)
  exact hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht.le)

theorem marks_cont : ContinuousOn marks (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  have e : 1 < (N:ℝ)*t := (div_lt_iff₀ ht').mp hN
  have he : marks =ᶠ[𝓝 t] fun x => ∑ n ∈ Finset.range N, mark n x := by
    filter_upwards [lt_mem_nhds ht', (isOpen_lt continuous_const
      (continuous_const.mul continuous_id)).mem_nhds e] with x hx hx'
    exact marks_truncate hx (le_of_lt hx')
  have hc : Continuous (fun x => ∑ n ∈ Finset.range N, mark n x) := by
    apply continuous_finsetSum
    intro n _
    exact ((cut_cont 1).comp (continuous_const.mul continuous_id)).const_mul _
  exact (hc.continuousAt.congr he.symm).continuousWithinAt

theorem smooth_one (s : ℂ) : smoothK 1 s = 1/(s*(s+1)) := by
  simp [smoothK, smoothDen, Finset.prod_range_succ]

theorem mark_mellin (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (mark n) s
      (LSeries.term (fun k => (vonMangoldt k : ℂ)) s n * smoothK 1 s) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [HasMellin, MellinConvergent, mellin, mark]
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hc := cut_mellin (d := 1) zero_lt_one (s := s) (by linarith)
  have hm := hasMellin_const_smul ((MellinConvergent.comp_mul_left h).mpr hc.1) (vonMangoldt n : ℂ)
  rw [mellin_comp_mul_left _ _ h,hc.2,ofReal_natCast,cpow_neg] at hm
  unfold mark
  simpa only [smul_eq_mul, LSeries.term_def, if_neg hn, div_eq_mul_inv, mul_assoc] using! hm

end PrimeGate

#print axioms PrimeGate.marks_cont
#print axioms PrimeGate.mark_mellin
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction
open scoped Topology ComplexOrder

namespace PrimeGate

theorem mark_norm_sum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ∫ t in Ioi (0:ℝ), ‖(t:ℂ)^(s-1) • mark n t‖) := by
  have h : 1 < (s.re:ℂ).re := hs
  have ha := LSeriesSummable_vonMangoldt h
  unfold LSeriesSummable at ha
  apply Complex.summable_ofReal.mp
  refine (ha.mul_right (smoothK 1 s.re)).congr fun n => ?_
  rw [← (mark_mellin n h).2, mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_mul,
    ofReal_cpow ht.le, ofReal_sub, ofReal_one, smul_eq_mul]
  exact congrArg (_ * ·) (eq_coe_norm_of_nonneg (mark_pos n t))

theorem marks_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin marks s = -deriv riemannZeta s / riemannZeta s * (1/(s*(s+1))) := by
  let a := fun n => (vonMangoldt n : ℂ)
  have e : LSeries a s = -deriv riemannZeta s / riemannZeta s :=
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [← e, ← smooth_one, LSeries, ← tsum_mul_right]
  have he : ∀ n : ℕ, LSeries.term a s n * smoothK 1 s =
      ∫ t in Ioi (0:ℝ), (t:ℂ)^(s-1) • mark n t := fun n => (mark_mellin n hs).2.symm
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm
    (F := fun n (t : ℝ) => (t:ℂ)^(s-1) • mark n t) (fun n => (mark_mellin n hs).1)
    (mark_norm_sum hs)]
  simp only [mellin, marks, smul_eq_mul, tsum_mul_left]

end PrimeGate

#print axioms PrimeGate.mark_norm_sum
#print axioms PrimeGate.marks_mellin
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction
open scoped Topology ComplexOrder

namespace PrimeGate

def gain (b : ℝ) (t : ℝ) : ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun x => (x:ℂ)^(-(b:ℂ))) t -
  (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) t

theorem gain_mellin {s : ℂ} {b : ℝ} (hs : 0 < s.re) (hb : b < s.re) :
    HasMellin (gain b) s (1/(s-b) - 1/s) := by
  have h₁ := hasMellin_cpow_Ioc (-(b:ℂ)) (s := s) (by rw [neg_re, ofReal_re]; linarith)
  have h₂ := hasMellin_one_Ioc hs
  unfold gain
  simpa only [h₁.2, h₂.2, sub_eq_add_neg] using! hasMellin_sub h₁.1 h₂.1

theorem gain_inv (b : ℝ) {x : ℝ} (hx : 0 < x) :
    gain b x⁻¹ = (((max x 1)^b-1:ℝ):ℂ) := by
  rcases le_or_gt 1 x with h|h
  · have ht : x⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr hx, inv_le_one_of_one_le₀ h⟩
    rw [gain, indicator_of_mem ht, indicator_of_mem ht, max_eq_left h, ← ofReal_neg,
      ← ofReal_cpow (inv_pos.mpr hx).le, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv,
      ofReal_sub, ofReal_one]
  · have ht : x⁻¹ ∉ Ioc (0:ℝ) 1 := fun ht => (one_lt_inv₀ hx).mpr h |>.not_ge ht.2
    simp [gain, indicator_of_notMem ht, max_eq_right h.le]

def ceilingTerm (b C : ℝ) (t : ℝ) : ℂ :=
  (C:ℂ) • gain b t + (1/2:ℂ) • gain 1 t

theorem ceiling_mellin {s : ℂ} {b : ℝ} (hs : 1 < s.re) (hb : b ≤ 1) (C : ℝ) :
    HasMellin (ceilingTerm b C) s (C * (1/(s-b)-1/s) + 1/2*(1/(s-1)-1/s)) := by
  have h₁ := gain_mellin (zero_lt_one.trans hs) (hb.trans_lt hs)
  have h₂ := gain_mellin (zero_lt_one.trans hs) hs
  have u := hasMellin_const_smul h₁.1 (C:ℂ)
  have v := hasMellin_const_smul h₂.1 (1/2:ℂ)
  have hv := hasMellin_add u.1 v.1
  rw [u.2,v.2,h₁.2,h₂.2,ofReal_one,smul_eq_mul,smul_eq_mul] at hv
  exact hv

end PrimeGate

#print axioms PrimeGate.gain_mellin
#print axioms PrimeGate.ceiling_mellin
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction
open scoped Topology ComplexOrder

namespace PrimeGate

def Cap (b C : ℝ) : Prop := ∀ x : ℝ, 1 < x → marks x⁻¹ ≤ ceilingTerm b C x⁻¹
def deficit (b C : ℝ) (t : ℝ) : ℂ := ceilingTerm b C t - marks t
def back (b C : ℝ) (x : ℝ) : ℂ := deficit b C x⁻¹

theorem ceiling_inv {x : ℝ} (hx : 0 < x) (b C : ℝ) :
    ceilingTerm b C x⁻¹ =
      ((C*((max x 1)^b-1)+1/2*(max x 1-1):ℝ):ℂ) := by
  rw [ceilingTerm, gain_inv _ hx, gain_inv _ hx, Real.rpow_one]
  push_cast
  simp only [smul_eq_mul]

theorem back_early {x : ℝ} (hx : 0 < x) (h : x ≤ 1) (b C : ℝ) :
    back b C x = 0 := by
  have ht : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr h
  simp [back, deficit, ceiling_inv hx, marks_zero ht, max_eq_right h]

theorem back_cont (b C : ℝ) : ContinuousOn (back b C) (Ioi 0) := by
  have h : ContinuousOn (fun x : ℝ => C*((max x 1)^b-1)+1/2*(max x 1-1)) (Ioi 0) := by
    have hm : Continuous (fun x : ℝ => (max x 1)^b) :=
      (continuous_id.max continuous_const).rpow_const fun x =>
        Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right x 1)))
    fun_prop
  have hm : ContinuousOn (fun x : ℝ => marks x⁻¹) (Ioi 0) :=
    marks_cont.comp (continuousOn_id.inv₀ fun _ hx => ne_of_gt hx) (fun x hx => show 0 < x⁻¹ from inv_pos.mpr hx)
  refine ((continuous_ofReal.comp_continuousOn h).sub hm).congr ?_
  intro x hx
  simp only [Pi.sub_apply, Function.comp_apply, back, deficit, ceiling_inv hx]

theorem back_bound {b C : ℝ} (hb : b ≤ 1) (hC : 0 ≤ C) (hp : Cap b C) {x : ℝ} (hx : 1 < x) :
    ‖back b C x‖ ≤ (C+1)*x := by
  have h0 : 0 ≤ back b C x := sub_nonneg.mpr (hp x hx)
  have h1 : back b C x ≤ ceilingTerm b C x⁻¹ := sub_le_self _ (marks_pos _)
  rw [ceiling_inv (zero_lt_one.trans hx), max_eq_left hx.le] at h1
  have h2 := (Complex.le_def.mp h1).1
  rw [ofReal_re] at h2
  have h3 : ‖back b C x‖ = (back b C x).re :=
    (congrArg Complex.re (eq_coe_norm_of_nonneg h0)).symm
  have ht : x^b ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx.le hb
  rw [h3]
  nlinarith only [h2, hx, hC, mul_le_mul_of_nonneg_left ht hC]

theorem back_growth {b C : ℝ} (hb : b ≤ 1) (hC : 0 ≤ C) (hp : Cap b C) :
    back b C =O[atTop] (fun x : ℝ => x ^ (-(-1:ℝ))) := by
  refine IsBigO.of_bound (C+1) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg (by linarith : 0 ≤ x)]
  exact back_bound hb hC hp hx

end PrimeGate

#print axioms PrimeGate.back_bound
#print axioms PrimeGate.back_growth
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction
open scoped Topology ComplexOrder

namespace PrimeGate

theorem deficit_converges {b C : ℝ} (hb : b ≤ 1) (hC : 0 ≤ C) (hp : Cap b C)
    {s : ℂ} (hs : 1 < s.re) : MellinConvergent (deficit b C) s := by
  have h : MellinConvergent (back b C) (-s) :=
    mellinConvergent_of_isBigO_rpow ((back_cont b C).locallyIntegrableOn measurableSet_Ioi)
      (back_growth hb hC hp) (by rw [neg_re]; linarith)
      (zero_start (fun _ hx hx' => back_early hx hx' b C) ((-s).re-1)) (by linarith)
  have h' : MellinConvergent (fun x : ℝ => deficit b C (x^(-1:ℝ))) (-s) := by
    simp only [Real.rpow_neg_one]
    exact h
  simpa using (MellinConvergent.comp_rpow (by norm_num : (-1:ℝ) ≠ 0)).mp h'

theorem deficit_mellin {b C : ℝ} (hb : b ≤ 1) (hC : 0 ≤ C) (hp : Cap b C)
    {s : ℂ} (hs : 1 < s.re) :
    mellin (deficit b C) s = C * (1/(s-b)-1/s) + 1/2*(1/(s-1)-1/s) -
      (-deriv riemannZeta s / riemannZeta s * (1/(s*(s+1)))) := by
  have hm := ceiling_mellin hs hb C
  have e := (hasMellin_sub hm.1 (deficit_converges hb hC hp hs)).2
  have he : (fun t => ceilingTerm b C t - deficit b C t) = marks := by
    funext t
    rw [deficit, sub_sub_cancel]
  rw [he, marks_mellin hs, hm.2] at e
  rw [e, sub_sub_cancel]

theorem mirror_log {s : ℂ} (hs : 1 < s.re) :
    logDeriv mirror (-s) = -(1/(s-1) + deriv riemannZeta s / riemannZeta s) := by
  have h0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hz := riemannZeta_ne_zero_of_one_le_re hs.le
  have he : regularZeta =ᶠ[𝓝 s] fun z => (z-1)*riemannZeta z := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with z hz₀ hz₁
    exact regularZeta_eq hz₀ hz₁
  have hd : HasDerivAt regularZeta (1*riemannZeta s + (s-1)*deriv riemannZeta s) s :=
    (((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt).congr_of_eventuallyEq he
  have hu : HasDerivAt mirror ((1*riemannZeta s+(s-1)*deriv riemannZeta s)*(-1)) (-s) := by
    exact ((show HasDerivAt regularZeta (1*riemannZeta s + (s-1)*deriv riemannZeta s) (-(-s)) by
      rwa [neg_neg]).comp (-s) (hasDerivAt_id' (-s)).neg)
  rw [logDeriv_apply, hu.deriv, mirror, neg_neg, regularZeta_eq h0 h1]
  have hne := sub_ne_zero.mpr h1
  field_simp

end PrimeGate

#print axioms PrimeGate.deficit_mellin
#print axioms PrimeGate.mirror_log
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction
open scoped Topology ComplexOrder

namespace PrimeGate

theorem detector_eq {b C : ℝ} (hb : b ≤ 1) (hC : 0 ≤ C) (hp : Cap b C)
    {s : ℂ} (hs : 1 < s.re) :
    detector b C (-s) = mellin (deficit b C) s := by
  have h0 := ne_zero_of_one_lt_re hs
  have h1 : s-1 ≠ 0 := ne_zero_of_re_pos (by rw [sub_re,one_re]; linarith)
  have h2 : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re,one_re]; linarith)
  have h3 : s-(b:ℂ) ≠ 0 := ne_zero_of_re_pos (by rw [sub_re,ofReal_re]; linarith)
  have hz := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [deficit_mellin hb hC hp hs, detector, mirror_log hs, slope, drift, neg_neg,
    sub_neg_eq_add, add_comm (1:ℂ) s]
  field_simp
  ring

theorem right_of_cap {b C : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (hp : Cap b C) : RightFree b := by
  refine right_of_mellin (a := -1) (C := C) (g := back b C) hb
    (fun _ hx hx' => back_early hx hx' b C) (fun x hx => sub_nonneg.mpr (hp x hx))
    (back_cont b C) (back_growth hb' hC hp) ?_
  intro z hz
  unfold back
  rw [mellin_comp_inv, ← detector_eq hb' hC hp (by rw [neg_re]; linarith), neg_neg]

theorem RH_of_cap (h : ∀ b : ℝ, 1/2 < b → b < 1 → ∃ C : ℝ, 0 ≤ C ∧ Cap b C) :
    RiemannHypothesis := by
  apply RH_of_right
  intro s hs
  obtain ⟨b,hb,h'⟩ := exists_between (lt_min hs (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨hbs,hb1⟩ := lt_min_iff.mp h'
  obtain ⟨C,hC,hp⟩ := h b hb hb1
  exact right_of_cap hb.le hb1.le hC hp s hbs

theorem W_of_cap (h : ∀ b : ℝ, 1/2 < b → b < 1 → ∃ C : ℝ, 0 ≤ C ∧ Cap b C) : W :=
  W_of_RH (RH_of_cap h)

end PrimeGate

#print axioms PrimeGate.detector_eq
#print axioms PrimeGate.right_of_cap
#print axioms PrimeGate.RH_of_cap
#print axioms PrimeGate.W_of_cap
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction Finset
open scoped Topology ComplexOrder

namespace PrimeGate

def bill (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, ((N:ℝ)-n) * vonMangoldt n

def BillBound (b C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → bill N ≤ (N:ℝ)^2/2 + C*N*(N:ℝ)^b

theorem one_mark {x : ℝ} (hx : 0 < x) {N n : ℕ} (hn : n < N) (hl : x ≤ N) :
    mark n x⁻¹ ≤ ((((N:ℝ)-n)*vonMangoldt n/x:ℝ):ℂ) := by
  have h : max (1-(n:ℝ)*x⁻¹) 0 ≤ ((N:ℝ)-n)/x := by
    rw [max_le_iff, ← div_eq_mul_inv]
    constructor
    · rw [le_div_iff₀ hx, sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']
      linarith
    · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn.le)) hx.le
  rw [mark, smoothCut, pow_one, ← ofReal_mul]
  apply real_le_real.mpr
  refine (mul_le_mul_of_nonneg_left h vonMangoldt_nonneg).trans ?_
  exact le_of_eq (by ring)

theorem marks_le_bill {x : ℝ} (hx : 0 < x) {N : ℕ} (hl : x ≤ N) :
    marks x⁻¹ ≤ ((bill N / x : ℝ):ℂ) := by
  have h : 1 ≤ (N:ℝ)*x⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hx]
    exact hl
  rw [marks_truncate (inv_pos.mpr hx) h, bill, Finset.sum_div, ofReal_sum]
  exact Finset.sum_le_sum fun _ hn => one_mark hx (Finset.mem_range.mp hn) hl

theorem marks_small {x : ℝ} (hx : 0 < x) (hx' : x ≤ 2) : marks x⁻¹ = 0 := by
  have h := marks_le_bill hx (N := 2) (by norm_num; exact hx')
  exact le_antisymm (by simpa [bill, Finset.sum_range_succ] using h) (marks_pos _)

theorem bill_eq {N : ℕ} (hN : 0 < N) : marks (N:ℝ)⁻¹ = ((bill N / N : ℝ):ℂ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [marks_truncate (inv_pos.mpr hp) (N := N) (by rw [mul_inv_cancel₀ hp.ne']),
    bill, Finset.sum_div, ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have he : (n:ℝ)*(N:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
    exact_mod_cast (Finset.mem_range.mp hn).le
  rw [mark, smoothCut, pow_one, max_eq_left (sub_nonneg.mpr he), ← ofReal_mul]
  apply congrArg ((↑) : ℝ → ℂ)
  field_simp

end PrimeGate

#print axioms PrimeGate.marks_le_bill
#print axioms PrimeGate.bill_eq
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric Asymptotics MeasureTheory ArithmeticFunction Finset
open scoped Topology ComplexOrder

namespace PrimeGate

theorem rounding_cost {x y b C : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (hx : 2 ≤ x) (hy : x ≤ y) (hy' : y ≤ x+1) :
    (y^2/2 + C*y*y^b)/x ≤ (8+16*C)*(x^b-1) + 1/2*(x-1) := by
  have hx' : 0 < x := by linarith
  have hxy : y ≤ 2*x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hr : 4/3 ≤ x^b := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hb)
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hx'.le, Real.sqrt_nonneg x]
  have ht : y^b ≤ 2*x^b := by
    refine (Real.rpow_le_rpow hy0 hxy hb0).trans ?_
    rw [Real.mul_rpow (by norm_num) hx'.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb'
  have he : C*y*y^b ≤ C*(2*x)*(2*x^b) := by gcongr
  have hu : y^2 ≤ (x+1)^2 := by gcongr
  rw [div_le_iff₀ hx']
  have h₁ : 0 ≤ x*(3*x^b-4) := mul_nonneg hx'.le (by linarith)
  have h₂ : 0 ≤ C*x*(3*x^b-4) := mul_nonneg (by positivity) (by linarith)
  nlinarith only [h₁,h₂,he,hu,hx]

theorem cap_of_bill {b C : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (hp : BillBound b C) : Cap b (8+16*C) := by
  intro x hx
  have hx' := zero_lt_one.trans hx
  rw [ceiling_inv hx', max_eq_left hx.le]
  rcases le_or_gt x 2 with h|h
  · rw [marks_small hx' h]
    apply zero_le_real.mpr
    have h₀ : 1 ≤ x^b := Real.one_le_rpow hx.le (by linarith)
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₀))
      (mul_nonneg (by norm_num) (by linarith))
  · have hn : 2 ≤ ⌈x⌉₊ := by
      exact_mod_cast (h.le.trans (Nat.le_ceil x))
    refine (marks_le_bill hx' (Nat.le_ceil x)).trans (real_le_real.mpr ?_)
    exact (div_le_div_of_nonneg_right (hp _ hn) hx'.le).trans
      (rounding_cost hb hb' hC h.le (Nat.le_ceil x) (Nat.ceil_lt_add_one hx'.le).le)

theorem right_of_bill {b C : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (hp : BillBound b C) : RightFree b :=
  right_of_cap hb hb' (by positivity : 0 ≤ 8+16*C) (cap_of_bill hb hb' hC hp)

theorem RH_of_bill (h : ∀ b : ℝ, 1/2 < b → b < 1 → ∃ C : ℝ, 0 ≤ C ∧ BillBound b C) :
    RiemannHypothesis := by
  apply RH_of_cap
  intro b hb hb'
  obtain ⟨C,hC,hp⟩ := h b hb hb'
  exact ⟨8+16*C,by positivity,cap_of_bill hb.le hb'.le hC hp⟩

theorem W_of_bill (h : ∀ b : ℝ, 1/2 < b → b < 1 → ∃ C : ℝ, 0 ≤ C ∧ BillBound b C) :
    W := W_of_RH (RH_of_bill h)

end PrimeGate

#print axioms PrimeGate.rounding_cost
#print axioms PrimeGate.cap_of_bill
#print axioms PrimeGate.right_of_bill
#print axioms PrimeGate.RH_of_bill
#print axioms PrimeGate.W_of_bill
end RoundTwo
end

noncomputable section
namespace RoundTwo
open ArithmeticFunction Finset Filter
open scoped Topology

namespace PrimeGate

def rootFactor (n : ℕ) := if IsPrimePow n then n.minFac else 1
def oddFactor (n : ℕ) := if n.sqrt ^ 2 = n then 1 else rootFactor n
def oddProduct (N : ℕ) := ∏ n ∈ range N, (oddFactor n)^(N-n)
def side (i N : ℕ) := ∏ k ∈ range N, (k+1+i)^((k+1)*(N-(k+1)))
def ProductBound : Prop :=
  ∀ N : ℕ, 2 ≤ N → oddProduct N * side 0 N ≤ side 1 N

theorem root_pos (n : ℕ) : 0 < rootFactor n := by
  unfold rootFactor
  split
  · exact Nat.minFac_pos n
  · exact Nat.zero_lt_one

theorem odd_pos (n : ℕ) : 0 < oddFactor n := by
  unfold oddFactor
  split
  · exact Nat.zero_lt_one
  · exact root_pos n

theorem product_pos (N : ℕ) : 0 < oddProduct N :=
  prod_pos fun n _ => pow_pos (odd_pos n) _

theorem side_pos (i N : ℕ) : 0 < side i N :=
  prod_pos fun k _ => pow_pos (by omega) _

theorem root_log (n : ℕ) : Real.log (rootFactor n) = vonMangoldt n := by
  by_cases h : IsPrimePow n <;> simp [rootFactor, h, vonMangoldt_apply]

theorem odd_log (n : ℕ) : Real.log (oddFactor n) =
    if n.sqrt ^ 2 = n then 0 else vonMangoldt n := by
  unfold oddFactor
  split <;> simp [root_log]

theorem product_log (N : ℕ) :
    Real.log (oddProduct N) = ∑ n ∈ range N, ((N:ℝ)-n) *
      (if n.sqrt ^ 2 = n then 0 else vonMangoldt n) := by
  rw [oddProduct, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun n hn => ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (mem_range.mp hn).le, odd_log]
  · intro n _
    exact_mod_cast (pow_pos (odd_pos n) (N-n)).ne'

theorem side_log (i N : ℕ) :
    Real.log (side i N) =
      ∑ k ∈ range N, ((k:ℝ)+1)*((N:ℝ)-(k+1))*Real.log ((k:ℝ)+1+i) := by
  rw [side, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun k hk => ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_sub (mem_range.mp hk)]
    push_cast
    rfl
  · intro n _
    positivity

end PrimeGate

#print axioms PrimeGate.product_log
#print axioms PrimeGate.side_log
end RoundTwo
end

noncomputable section
namespace RoundTwo
open ArithmeticFunction Finset Filter
open scoped Topology

namespace PrimeGate

theorem log_step {x : ℝ} (hx : 0 < x) :
    x*(Real.log (x+1) - Real.log x) ≤ 1 := by
  rw [← Real.log_div (by positivity) hx.ne']
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < (x+1) / x by positivity)) hx.le) ?_
  exact le_of_eq (by field_simp; ring)

theorem triangle (N : ℕ) :
    (∑ k ∈ range N, ((N:ℝ)-(k+1))) = N*((N:ℝ)-1)/2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (∑ k ∈ range N, ((N:ℝ)+1-(k+1))) =
        (∑ k ∈ range N, ((N:ℝ)-(k+1))) + ∑ _k ∈ range N, (1:ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_range_succ, Nat.cast_succ, e, ih]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

theorem side_cost (N : ℕ) : Real.log (side 1 N) - Real.log (side 0 N) ≤ (N:ℝ)^2/2 := by
  rw [side_log, side_log, ← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range N, ((N:ℝ)-(k+1)) := by
      refine sum_le_sum fun k hk => ?_
      have he : (k:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hk
      simp only [Nat.cast_one, Nat.cast_zero, add_zero]
      nlinarith only [mul_le_mul_of_nonneg_right
        (log_step (by positivity : 0 < (k:ℝ)+1)) (sub_nonneg.mpr he)]
    _ ≤ _ := by rw [triangle]; nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem cost_of_product (hp : ProductBound) {N : ℕ} (hN : 2 ≤ N) :
    Real.log (oddProduct N) ≤ (N:ℝ)^2/2 := by
  have h0 : 0 < (oddProduct N : ℝ) := by exact_mod_cast product_pos N
  have h1 : 0 < (side 0 N : ℝ) := by exact_mod_cast side_pos 0 N
  have h2 : (oddProduct N : ℝ) * side 0 N ≤ side 1 N := by exact_mod_cast hp N hN
  have h := Real.log_le_log (mul_pos h0 h1) h2
  rw [Real.log_mul h0.ne' h1.ne'] at h
  linarith [side_cost N]

end PrimeGate

#print axioms PrimeGate.side_cost
#print axioms PrimeGate.cost_of_product
end RoundTwo
end

noncomputable section
namespace RoundTwo
open ArithmeticFunction Finset Filter
open scoped Topology

namespace PrimeGate

def squareSet (N : ℕ) := (range N).filter fun n => n.sqrt ^ 2 = n

theorem square_card (N : ℕ) : (squareSet N).card ≤ N.sqrt+1 := by
  have hi : Set.InjOn Nat.sqrt (squareSet N) := by
    intro a ha b hb h
    have ha' : a.sqrt ^ 2 = a := (mem_filter.mp ha).2
    have hb' : b.sqrt ^ 2 = b := (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (fun x : ℕ => x^2) h).trans hb')
  have hs : (squareSet N).image Nat.sqrt ⊆ range (N.sqrt+1) := by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.sqrt_le_sqrt (mem_range.mp (mem_filter.mp hn).1).le))
  rw [← card_image_of_injOn hi]
  simpa using card_le_card hs

theorem cost_squares (N : ℕ) :
    bill N - Real.log (oddProduct N) ≤
      ((N.sqrt:ℝ)+1) * ((N:ℝ)*Real.log N) := by
  have he : bill N - Real.log (oddProduct N) =
      ∑ n ∈ squareSet N, ((N:ℝ)-n)*vonMangoldt n := by
    rw [bill, product_log, ← sum_sub_distrib, squareSet, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp
  rw [he]
  calc
    _ ≤ ∑ _n ∈ squareSet N, (N:ℝ)*Real.log N := by
      refine sum_le_sum fun n hn => ?_
      have h := mem_range.mp (mem_filter.mp hn).1
      by_cases hn' : n = 0
      · rw [hn']
        simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Real.log_natCast_nonneg N)
      have h1 : vonMangoldt n ≤ Real.log N :=
        vonMangoldt_le_log.trans (Real.log_le_log
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn')) (by exact_mod_cast h.le))
      exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) h1
        vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast square_card N)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

theorem sqrt_cost {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb : 1/2 < b) :
    ((N.sqrt:ℝ)+1) * ((N:ℝ)*Real.log N) ≤ (2/(b-1/2)) * N * (N:ℝ)^b := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h : 1 ≤ (N.sqrt:ℝ) := by
    exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < N))
  have hr : (N.sqrt:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
  have he : 0 < b-1/2 := by linarith
  calc
    _ ≤ (2*(N:ℝ)^(1/2:ℝ))*((N:ℝ)*((N:ℝ)^(b-1/2)/(b-1/2))) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div hp.le he) hp.le)
        (mul_nonneg hp.le (Real.log_natCast_nonneg _)) (by positivity)
    _ = _ := by
      rw [show (N:ℝ)^b = (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(b-1/2) by
        rw [← Real.rpow_add hp]; ring_nf]
      ring

end PrimeGate

#print axioms PrimeGate.square_card
#print axioms PrimeGate.cost_squares
#print axioms PrimeGate.sqrt_cost
end RoundTwo
end

noncomputable section
namespace RoundTwo
open ArithmeticFunction Finset Filter
open scoped Topology

namespace PrimeGate

theorem bill_of_product (hp : ProductBound) {b : ℝ} (hb : 1/2 < b) :
    BillBound b (2/(b-1/2)) := by
  intro N hN
  have h := (cost_squares N).trans (sqrt_cost hN hb)
  linarith [cost_of_product hp hN]

theorem RH_of_product (hp : ProductBound) : RiemannHypothesis := by
  apply RH_of_bill
  intro b hb _
  exact ⟨2/(b-1/2), div_nonneg (by norm_num) (by linarith), bill_of_product hp hb⟩

theorem W_of_product (hp : ProductBound) : W := W_of_RH (RH_of_product hp)

#check ProductBound
#check RH_of_bill
#check right_of_bill
#check RH_of_product
#check W_of_product

end PrimeGate

#print axioms PrimeGate.bill_of_product
#print axioms PrimeGate.RH_of_product
#print axioms PrimeGate.W_of_product
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

theorem multiples {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) :
    (∑ m ∈ Icc 1 ⌊x / n⌋₊, f (n*m)) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, if n ∣ k then f k else 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (Icc 1 ⌊x / n⌋₊).image (fun m => n*m) =
      (Icc 1 ⌊x⌋₊).filter (fun k => n ∣ k) := by
    ext k
    rw [mem_image,mem_filter,mem_Icc]
    constructor
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      refine ⟨⟨Nat.mul_pos hn hm1,(Nat.le_floor_iff hx).mpr ?_⟩,dvd_mul_right _ _⟩
      rw [Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ hp).mp ((Nat.le_floor_iff (by positivity)).mp hm2)
    · rintro ⟨⟨hk,hkx⟩,m,rfl⟩
      refine ⟨m,mem_Icc.mpr ⟨?_,(Nat.le_floor_iff (by positivity)).mpr ?_⟩,rfl⟩
      · by_contra! h
        rw [show m = 0 by omega,mul_zero] at hk
        omega
      · rw [le_div_iff₀ hp,mul_comm,← Nat.cast_mul]
        exact (Nat.le_floor_iff hx).mp hkx
  rw [← sum_filter,← he,sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hn h

theorem short_mu {k N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N) :
    (∑ n ∈ Icc 1 N, if n ∣ k then (μ n : ℂ) else 0) =
      if k=1 then 1 else 0 := by
  have he : (Icc 1 N).filter (fun n => n ∣ k) = k.divisors := by
    ext n
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    refine ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨⟨?_,(Nat.le_of_dvd hk h.1).trans hN⟩,h.1⟩⟩
    exact Nat.pos_of_dvd_of_pos h.1 hk
  have hz : (∑ n ∈ k.divisors, μ n) = if k=1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  rw [← sum_filter,he,← Int.cast_sum,hz]
  split <;> simp

theorem undo {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hN : x ≤ N) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, (μ n : ℂ) * ∑ m ∈ Icc 1 ⌊x / n⌋₊, f (n*m)) = f 1 := by
  have hx0 := zero_le_one.trans hx
  have ht : ⌊x⌋₊ ≤ N := by
    exact_mod_cast (Nat.floor_le hx0).trans hN
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 ⌊x⌋₊,
         (if n ∣ k then (μ n : ℂ) else 0) * f k := by
      refine sum_congr rfl fun n hn => ?_
      rw [multiples hx0 (show 0 < n from (mem_Icc.mp hn).1),mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split <;> simp
    _ = ∑ k ∈ Icc 1 ⌊x⌋₊, if k=1 then f k else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_mul,short_mu (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans ht)]
      split <;> simp
    _ = f 1 := by
      have h1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
      simp [h1]

end ShortGate

#print axioms ShortGate.short_mu
#print axioms ShortGate.undo
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Finset

def wave (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^s + 1/(s-1)

def comb (s : ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, wave s (x / m)

theorem scale_sum {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hN : x ≤ N) (s : ℂ) :
    (∑ n ∈ Icc 1 N, (μ n : ℂ) * comb s (x / n)) = wave s x := by
  have h := undo hx hN (fun k => wave s (x / k))
  simp only [Nat.cast_mul,Nat.cast_one,div_one,div_mul_eq_div_div] at h
  exact h

theorem comb_early {x : ℝ} (hx : x < 1) (s : ℂ) : comb s x = 0 := by
  have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [comb,h0]

theorem comb_expand {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    comb s x = (x:ℂ)^s*(∑ k ∈ Icc 1 ⌊x⌋₊, (k:ℂ)^(-s)) + (⌊x⌋₊:ℂ)/(s-1) := by
  rw [comb]
  simp only [wave,sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul,mul_one_div,mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [ofReal_div,div_cpow_ofReal_nonneg hx (Nat.cast_nonneg k),ofReal_natCast,cpow_neg,
    div_eq_mul_inv]

theorem comb_meas (s : ℂ) : Measurable (comb s) := by
  have hf : Measurable (fun x : ℝ => ⌊x⌋₊) := by fun_prop
  let F (m : ℕ) (x : ℝ) := ∑ k ∈ Icc 1 m, wave s (x/k)
  have hg : Measurable (fun y : ℕ × ℝ => F y.1 y.2) := by
    apply measurable_from_prod_countable_right
    intro m
    change Measurable (F m)
    unfold F wave
    fun_prop
  exact hg.comp (hf.prodMk measurable_id)

end ShortGate

#print axioms ShortGate.scale_sum
#print axioms ShortGate.comb_expand
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Set

theorem primitive_bound {s : ℂ} (hs : 1/2 ≤ s.re) {m : ℝ} (hm : 0 < m) :
    ‖fracTail s m‖ ≤ 2 / m^s.re := by
  have hr : 0 < s.re := by linarith
  have hlt : -(s.re+1) < -1 := by linarith
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hlt hm) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := m))] with x hx
    have hn := hm.trans (show m < x from hx)
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hn,neg_re,add_re,one_re]
    exact mul_le_of_le_one_left (by positivity) (fracWeight_le x)
  · rw [integral_Ioi_rpow_of_lt hlt hm,show -(s.re+1)+1 = -s.re by ring,
      Real.rpow_neg hm.le,neg_div_neg_eq]
    have hx : 0 < m^s.re := by positivity
    field_simp
    linarith

theorem sample_bound {s : ℂ} (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s = 0) {m : ℕ} (hm : 1 ≤ m) :
    ‖(m:ℂ)^s*(∑ k ∈ Finset.Icc 1 m, (k:ℂ)^(-s)) + (m:ℂ)/(s-1)‖ ≤ 2*‖s‖ := by
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have ht := zeta_truncation (by linarith : 0 < s.re) hs1 hm
  rw [hz,eq_comm,sub_eq_zero] at ht
  have h0 : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (m:ℂ)^s * (m:ℂ)^(-s) = 1 := by
    rw [← cpow_add _ _ h0,add_neg_cancel,cpow_zero]
  have h := congrArg (fun z : ℂ => (m:ℂ)^s*z) ht
  rw [mul_add,mul_div_assoc',← mul_assoc,he,one_mul] at h
  rw [h,norm_mul,norm_mul,norm_natCast_cpow_of_pos (show 0 < m from hm)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (primitive_bound hs hmp) (norm_nonneg _)) (by positivity)).trans_eq ?_
  field_simp

theorem power_step {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖(x:ℂ)^s-1‖ ≤ (x-1)*‖s‖ := by
  have h0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hi : ‖∫ y : ℝ in (1:ℝ)..x, (y:ℂ)^(s-1)‖ ≤ 1 * |x-1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hx] at hy
    have h1 : 1 < y := hy.1
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans h1),sub_re,one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)
  rw [integral_cpow (Or.inl (by rw [sub_re,one_re];linarith)),sub_add_cancel,
    ofReal_one,one_cpow,norm_div,one_mul,abs_of_nonneg (sub_nonneg.mpr hx)] at hi
  exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mp hi

end ShortGate

#print axioms ShortGate.primitive_bound
#print axioms ShortGate.sample_bound
#print axioms ShortGate.power_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def cap (s : ℂ) := 4*‖s‖+‖s‖/‖s-1‖

theorem cap_pos {s : ℂ} (hs : 1/2 ≤ s.re) : 0 < cap s := by
  have h : 0 < ‖s‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by linarith))
  unfold cap
  positivity

theorem comb_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) (x : ℝ) : ‖comb s x‖ ≤ cap s := by
  by_cases hx : x < 1
  · rw [comb_early hx,norm_zero]
    exact (cap_pos hs).le
  have hx1 := le_of_not_gt hx
  have hx0 := zero_le_one.trans hx1
  have h1 : s ≠ 1 := by rintro rfl; simp at hu
  let m := ⌊x⌋₊
  have hm : 1 ≤ m := (Nat.le_floor_iff hx0).mpr (by simpa using hx1)
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le hmr
  let q := x / m
  have hq : 1 ≤ q := (le_div_iff₀ hp).mpr (by simpa [m] using Nat.floor_le hx0)
  have hq0 := zero_lt_one.trans_le hq
  have hmq : (q-1)*(m:ℝ) ≤ 1 := by
    rw [sub_mul,one_mul,show q*(m:ℝ) = x from div_mul_cancel₀ x hp.ne']
    linarith [show x < (m:ℝ)+1 from Nat.lt_floor_add_one x]
  have hq2 : q ≤ 2 := by nlinarith
  have hc : ‖(q:ℂ)^s‖ ≤ 2 := by
    rw [norm_cpow_eq_rpow_re_of_pos hq0]
    exact (Real.rpow_le_rpow_of_exponent_le hq hu.le).trans (by simpa using hq2)
  have hd : ‖((q:ℂ)^s-1)*(m:ℂ)/(s-1)‖ ≤ ‖s‖/‖s-1‖ := by
    rw [norm_div,norm_mul,norm_natCast]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (power_step hs hu.le hq) hp.le).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (norm_nonneg _) hmq
  let u := ∑ k ∈ Finset.Icc 1 m, (k:ℂ)^(-s)
  have he : (q:ℂ)^s * (m:ℂ)^s = (x:ℂ)^s := by
    have hr : q*(m:ℝ)=x := div_mul_cancel₀ x hp.ne'
    rw [← ofReal_natCast,← mul_cpow_ofReal_nonneg hq0.le hp.le,← ofReal_mul,hr]
  have ht : comb s x = (q:ℂ)^s*((m:ℂ)^s*u + (m:ℂ)/(s-1)) -
      ((q:ℂ)^s-1)*(m:ℂ)/(s-1) := by
    rw [comb_expand hx0,mul_add,← mul_assoc,he]
    change (x:ℂ)^s*u + (m:ℂ)/(s-1) = _
    ring
  rw [ht]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hd)
  rw [norm_mul]
  exact (mul_le_mul hc (sample_bound hs h1 hz hm) (norm_nonneg _) (by norm_num)).trans_eq
    (by ring)

end ShortGate

#print axioms ShortGate.cap_pos
#print axioms ShortGate.comb_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Set

def area (s : ℂ) (x : ℝ) := ∫ t in (0:ℝ)..x, comb s t

def mass (s : ℂ) (N n : ℕ) := (n:ℂ)*area s (N / (n:ℝ))

theorem area_small {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (s : ℂ) :
    area s x = 0 := by
  have he : area s x = ∫ _t in (0:ℝ)..x, (0:ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hx
    intro t ht
    exact comb_early (ht.2.trans_le hu) s
  simpa using he

theorem mass_end {N : ℕ} (hN : 0 < N) (s : ℂ) : mass s N N = 0 := by
  have hp : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mass,div_self hp,area_small zero_le_one le_rfl,mul_zero]

variable {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
include hs hu hz

theorem comb_integrable {a b : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    IntervalIntegrable (fun x => comb s (f x)) volume a b := by
  refine (intervalIntegrable_const (c := cap s)).mono_fun'
    ((comb_meas s).comp hf).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => comb_le hs hu hz (f x)

theorem area_step {x y : ℝ} (hxy : x ≤ y) :
    ‖area s y-area s x‖ ≤ cap s * (y-x) := by
  have he : area s x + (∫ t in x..y, comb s t) = area s y :=
    intervalIntegral.integral_add_adjacent_intervals
      (comb_integrable hs hu hz measurable_id) (comb_integrable hs hu hz measurable_id)
  rw [← he,add_sub_cancel_left]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t _ => comb_le hs hu hz t)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hxy)])

theorem area_norm {x : ℝ} (hx : 0 ≤ x) : ‖area s x‖ ≤ cap s * x := by
  simpa only [area_small le_rfl zero_le_one,sub_zero] using area_step hs hu hz hx

theorem mass_integral (N n : ℕ) (hn : 1 ≤ n) :
    (∫ x in (1:ℝ)..N, comb s (x / n)) = mass s N n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp0 := zero_lt_one.trans_le hp
  have hi (a b : ℝ) : IntervalIntegrable (comb s) volume a b :=
    comb_integrable hs hu hz measurable_id
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1/n)) (hi (1/n) (N/n))
  rw [show (∫ t in (0:ℝ)..1/n, comb s t) = 0 from
    area_small (by positivity) ((div_le_iff₀ hp0).mpr (by simpa using hp)) s,
    zero_add] at he
  rw [intervalIntegral.integral_comp_div (comb s) hp0.ne',he,real_smul,ofReal_natCast]
  rfl

end ShortGate

#print axioms ShortGate.mass_end
#print axioms ShortGate.area_step
#print axioms ShortGate.mass_integral
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Finset

theorem mass_step {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖mass s N (n+1) - mass s N n‖ ≤ (2*cap s*N)/((n:ℝ)+1) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let x : ℝ := N / n
  let y : ℝ := N / ((n:ℝ)+1)
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : y ≤ x :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn0 (by linarith)
  have he : mass s N (n+1) - mass s N n =
      area s y - n*(area s x-area s y) := by
    unfold mass x y
    push_cast
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_natCast]
  refine (add_le_add (area_norm hs hu hz hy)
    (mul_le_mul_of_nonneg_left (area_step hs hu hz hxy) hn0.le)).trans_eq ?_
  unfold x y
  field_simp
  ring

theorem mass_sum {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, mass s N n * (μ n : ℂ)) = ∫ x in (1:ℝ)..N, wave s x := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hi : ∀ n ∈ Icc 1 N,
      IntervalIntegrable (fun x : ℝ => (μ n : ℂ) * comb s (x/n)) volume 1 N :=
    fun n _ => (comb_integrable hs hu hz (f := fun x : ℝ => x / n)
      (by fun_prop)).const_mul _
  calc
    _ = ∑ n ∈ Icc 1 N, ∫ x in (1:ℝ)..N, (μ n : ℂ) * comb s (x/n) := by
      refine sum_congr rfl fun n h => ?_
      rw [intervalIntegral.integral_const_mul,mass_integral hs hu hz N n (mem_Icc.mp h).1,
        mul_comm]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum hi]
      apply intervalIntegral.integral_congr_Ioo_of_le hn
      intro x hx
      exact scale_sum hx.1.le hx.2.le s

end ShortGate

#print axioms ShortGate.mass_step
#print axioms ShortGate.mass_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Finset

def mertens (n : ℕ) : ℤ := ∑ j ∈ range (n+1), μ j

def budget (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (N-1), |(mertens n : ℝ)|/((n:ℝ)+1)

theorem budget_nonneg (N : ℕ) : 0 ≤ budget N := by
  unfold budget
  exact sum_nonneg fun i _ => by positivity

theorem mass_parts {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    (∑ n ∈ Icc 1 N, mass s N n * (μ n : ℂ)) =
    -∑ n ∈ Icc 1 (N-1), (mass s N (n+1)-mass s N n) * (mertens n : ℂ) := by
  have h := sum_Ioc_by_parts (mass s N) (fun n => (μ n : ℂ)) (show 0 < N from hN)
  have h0 : (μ 0 : ℂ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,
    mass_end hN s,zero_mul,sum_range_one,h0,mul_zero,sub_zero,zero_sub] at h
  simpa only [mertens,Int.cast_sum] using h

theorem wave_budget {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∫ x in (1:ℝ)..N, wave s x‖ ≤ 2*cap s*N*budget N := by
  rw [← mass_sum hs hu hz hN,mass_parts hN,norm_neg,budget,mul_sum]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun n hn => ?_
  rw [norm_mul,Complex.norm_intCast]
  exact (mul_le_mul_of_nonneg_right (mass_step hs hu hz N (mem_Icc.mp hn).1)
    (abs_nonneg _)).trans_eq (by ring)

end ShortGate

#print axioms ShortGate.mass_parts
#print axioms ShortGate.wave_budget
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open Set

theorem wave_value {s : ℂ} (hs : 1/2 ≤ s.re) (N : ℕ) :
    (∫ x in (1:ℝ)..N, wave s x) =
      ((N:ℂ)^(s+1)-1)/(s+1) + ((N:ℂ)-1)*(1/(s-1)) := by
  have hl : -1 < s.re := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => (x:ℂ)^s) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (Or.inl (by linarith))
  unfold wave
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,integral_cpow (Or.inl hl),
    intervalIntegral.integral_const,Complex.real_smul,ofReal_sub,ofReal_natCast,
    ofReal_one,one_cpow]

theorem power_bound {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ)^s.re ≤ (2*cap s*budget N + 1/‖s-1‖)*‖s+1‖ + 1 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have ht : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re,one_re];linarith)
  let I : ℂ := ∫ x in (1:ℝ)..N, wave s x
  let z : ℂ := ((N:ℂ)-1)*(1/(s-1))
  have he : (N:ℂ)^(s+1) = (I-z)*(s+1)+1 := by
    unfold I z
    rw [wave_value hs,add_sub_cancel_right,div_mul_cancel₀ _ ht,sub_add_cancel]
  have hv : ‖z‖ ≤ N*(1/‖s-1‖) := by
    unfold z
    rw [norm_mul,norm_div,norm_one,← ofReal_natCast,← ofReal_one,← ofReal_sub,
      norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hn)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ‖(N:ℂ)^(s+1)‖ := by
      rw [norm_natCast_cpow_of_pos (show 0 < N from hN),add_re,one_re,
        Real.rpow_add hp,Real.rpow_one]
    _ = ‖(I-z)*(s+1)+1‖ := by rw [he]
    _ ≤ ‖(I-z)*(s+1)‖ + ‖(1:ℂ)‖ := norm_add_le _ _
    _ ≤ (2*cap s*N*budget N + N*(1/‖s-1‖))*‖s+1‖ + N := by
      rw [norm_mul,norm_one]
      exact add_le_add (mul_le_mul_of_nonneg_right ((norm_sub_le I z).trans
        (add_le_add (wave_budget hs hu hz hN) hv)) (norm_nonneg _)) hn
    _ = _ := by ring

end ShortGate

#print axioms ShortGate.wave_value
#print axioms ShortGate.power_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def SparseBudget : Prop :=
  ∀ b : ℝ, 1/2 < b → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ budget N ≤ (N:ℝ)^b

theorem zero_forces {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0)
    {b : ℝ} (hb : 1/2 < b) (hl : b < s.re) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^b < budget N := by
  have hu : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  let C := (2*cap s + 1/‖s-1‖)*‖s+1‖ + 1
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hl)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_gt_atTop C)] with N hN h
  change C < (N:ℝ)^(s.re-b) at h
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hNr
  have hq : 1 ≤ (N:ℝ)^b := Real.one_le_rpow hNr (by linarith)
  by_contra! hn
  rw [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at h
  apply h.not_ge
  refine (power_bound hs.le hu hz hN).trans ?_
  calc
    _ ≤ (2*cap s*(N:ℝ)^b + (1/‖s-1‖)*(N:ℝ)^b)*‖s+1‖ + (N:ℝ)^b := by
      have hc := cap_pos hs.le
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hn (by positivity))
        (le_mul_of_one_le_right (by positivity) hq)) (norm_nonneg _)) hq
    _ = C*(N:ℝ)^b := by unfold C; ring

theorem RH_of_sparseBudget (h : SparseBudget) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs hz
  obtain ⟨b,hb,hl⟩ := exists_between hs
  obtain ⟨L,hL⟩ := eventually_atTop.1 (zero_forces hs hz hb hl)
  obtain ⟨N,hN,hw⟩ := h b hb L
  exact (hL N hN).not_ge hw

theorem W_of_sparseBudget (h : SparseBudget) : W := W_of_RH (RH_of_sparseBudget h)

end ShortGate

#check ShortGate.SparseBudget
#check ShortGate.power_bound
#check ShortGate.RH_of_sparseBudget
#check ShortGate.W_of_sparseBudget
#print axioms ShortGate.zero_forces
#print axioms ShortGate.RH_of_sparseBudget
#print axioms ShortGate.W_of_sparseBudget
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def bend (f : ℕ → ℂ) (j : ℕ) := f (4*j+1) - 2*f (4*j+2) + f (4*j+3)

def mix (K : ℕ) (f : ℕ → ℂ) := ∑ j ∈ range K, bend f j

theorem mix_exact (K : ℕ) (f : ℕ → ℂ) : mix K f =
    (∑ m ∈ Icc 1 (4*K), f m) - 3*(∑ m ∈ Icc 1 (2*K), f (2*m)) +
      2*(∑ m ∈ Icc 1 K, f (4*m)) := by
  induction K with
  | zero => simp [mix]
  | succ K ih =>
    rw [show mix (K+1) f = mix K f + bend f K from sum_range_succ _ _,ih,bend,
      show 4*(K+1) = 4*K+1+1+1+1 by omega, show 2*(K+1) = 2*K+1+1 by omega]
    simp only [sum_Icc_succ_top (Nat.succ_pos _)]
    rw [show 2*(2*K+1)=4*K+2 by omega, show 2*(2*K+1+1)=4*K+1+1+1+1 by omega,
      show 4*(K+1)=4*K+1+1+1+1 by omega]
    ring

def profile (s : ℂ) (n : ℕ) := (n:ℂ)^(-s)

theorem comb_at (s : ℂ) (n : ℕ) :
    comb s n = (n:ℂ)^s*(∑ k ∈ Icc 1 n, profile s k) + (n:ℂ)/(s-1) := by
  simp only [comb_expand (Nat.cast_nonneg n),Nat.floor_natCast,ofReal_natCast,profile]

theorem comb_band (s : ℂ) (K : ℕ) :
    ((↑(4*K : ℕ) : ℂ)^s) * mix K (profile s) =
      comb s (4*K : ℕ) - 3*comb s (2*K : ℕ) + 2*comb s K := by
  have hi {d n : ℕ} (hd : 0 < d) (he : d*n=4*K) :
      ((↑(4*K : ℕ) : ℂ)^s) * (∑ m ∈ Icc 1 n, profile s (d*m)) =
        (n:ℂ)^s * ∑ m ∈ Icc 1 n, profile s m := by
    have hn : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [← he,Nat.cast_mul,natCast_mul_natCast_cpow,mul_sum,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hc : (d:ℂ)^s*(d:ℂ)^(-s)=1 := by
      rw [← cpow_add _ _ hn,add_neg_cancel,cpow_zero]
    rw [profile,Nat.cast_mul,natCast_mul_natCast_cpow,profile,mul_mul_mul_comm,hc,one_mul]
  rw [mix_exact,comb_at,comb_at,comb_at,mul_add,mul_sub,
    mul_left_comm _ (3:ℂ),mul_left_comm _ (2:ℂ),
    hi (d := 2) (n := 2*K) (by decide) (by omega),
    hi (d := 4) (n := K) (by decide) (by omega)]
  push_cast
  ring

theorem comb_mix_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) {K : ℕ} (hK : 1 ≤ K) :
    ‖mix K (profile s)‖ ≤ 6 * cap s / (↑(4*K : ℕ) : ℝ)^s.re := by
  have h4 : 0 < 4*K := by omega
  have hp : (0:ℝ) < (↑(4*K : ℕ) : ℝ)^s.re := by positivity
  rw [le_div_iff₀ hp,mul_comm,← norm_natCast_cpow_of_pos h4 s,← norm_mul,comb_band]
  refine (norm_add_le _ _).trans <|
    (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith [comb_le hs hu hz (4*K : ℕ),comb_le hs hu hz (2*K : ℕ),
    comb_le hs hu hz K]

end ShortGate

#print axioms ShortGate.mix_exact
#print axioms ShortGate.comb_band
#print axioms ShortGate.comb_mix_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def bendCost (s : ℂ) := ‖s‖^2 + 4*‖s‖

theorem bendCost_nonneg (s : ℂ) : 0 ≤ bendCost s := by unfold bendCost; positivity

theorem pair_charge {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖((↑((x+2)/x) : ℂ)^s) - 2*(↑((x+2)/(x+1)) : ℂ)^s + 1‖ ≤
      bendCost s / x^2 := by
  have hp := zero_lt_one.trans_le hx
  let r := (x+2)/(x+1)
  let z := 1+1/(x*(x+2))
  have hr : 1 ≤ r := by
    unfold r
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hz : 1 ≤ z := by unfold z; exact le_add_of_nonneg_right (by positivity)
  have h1 : r-1 ≤ 1/x := by
    rw [show r-1=1/(x+1) by unfold r; field_simp; ring]
    exact div_le_div_of_nonneg_left zero_le_one hp (by linarith)
  have h2 : z-1 ≤ 1/x^2 := by
    rw [show z-1=1/(x*(x+2)) by unfold z; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have he : (x+2)/x = z*(r*r) := by unfold z r; field_simp; ring
  let a := (r:ℂ)^s
  let b := (z:ℂ)^s
  have ha : ‖a-1‖ ≤ ‖s‖/x := by
    refine (power_step hs hu.le hr).trans ?_
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  have hb : ‖b-1‖ ≤ ‖s‖/x^2 := by
    refine (power_step hs hu.le hz).trans ?_
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring)
  have hc : ‖a‖ ≤ 2 := by
    unfold a
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hr)]
    refine (Real.rpow_le_rpow_of_exponent_le hr hu.le).trans ?_
    rw [Real.rpow_one]
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hr0 := zero_le_one.trans hr
  rw [he,ofReal_mul,mul_cpow_ofReal_nonneg (zero_le_one.trans hz) (mul_nonneg hr0 hr0),
    ofReal_mul,mul_cpow_ofReal_nonneg hr0 hr0]
  change ‖b*(a*a) - 2*a + 1‖ ≤ _
  rw [show b*(a*a) - 2*a + 1=(a-1)^2+(b-1)*a^2 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_mul,norm_pow]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by positivity)
      (by positivity))).trans_eq ?_
  unfold bendCost
  ring

theorem bend_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (j : ℕ) :
    ‖bend (profile s) j‖ ≤ bendCost s / ((↑(4*j+1 : ℕ) : ℝ)^2) *
      (↑(4*j+3 : ℕ) : ℝ)^(-s.re) := by
  let x := (↑(4*j+1 : ℕ) : ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (by omega : 1 ≤ 4*j+1)
  have hp := zero_lt_one.trans_le hx
  have he : (↑(4*j+3 : ℕ) : ℝ) = x+2 := by unfold x; push_cast; ring
  have he1 : (↑(4*j+2 : ℕ) : ℝ) = x+1 := by unfold x; push_cast; ring
  let a := (↑((x+2)/x) : ℂ)^s - 2*(↑((x+2)/(x+1)) : ℂ)^s + 1
  have hj : (↑(x+2) : ℂ) ^ s ≠ 0 := by
    rw [Ne,← norm_eq_zero,norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact ne_of_gt (by positivity)
  have hc : bend (profile s) j = a*(↑(x+2) : ℂ)^(-s) := by
    unfold bend profile a
    rw [← ofReal_natCast,← ofReal_natCast (4*j+2),← ofReal_natCast (4*j+3),
      he,he1,ofReal_div,div_cpow_ofReal_nonneg (by positivity) hp.le,
      ofReal_div,div_cpow_ofReal_nonneg (by positivity) (by positivity)]
    change (x:ℂ)^(-s) - 2*(↑(x+1) : ℂ)^(-s) + (↑(x+2) : ℂ)^(-s) = _
    simp only [cpow_neg,div_eq_mul_inv]
    have hi := mul_inv_cancel₀ hj
    calc
      _ = ((x:ℂ)^s)⁻¹ * ((↑(x+2) : ℂ)^s * ((↑(x+2) : ℂ)^s)⁻¹) -
            2*((↑(x+1) : ℂ)^s)⁻¹ * ((↑(x+2) : ℂ)^s * ((↑(x+2) : ℂ)^s)⁻¹) +
            ((↑(x+2) : ℂ)^s)⁻¹ := by rw [hi]; ring
      _ = _ := by ring
  rw [hc,he,norm_mul,norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]
  exact mul_le_mul_of_nonneg_right (pair_charge hs hu hx) (by positivity)

end ShortGate

#print axioms ShortGate.pair_charge
#print axioms ShortGate.bend_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def head (j : ℕ) : ℝ := ↑(4*j+1 : ℕ)

theorem head_one (j : ℕ) : 1 ≤ head j := by
  unfold head
  exact_mod_cast (by omega : 1 ≤ 4*j+1)

theorem head_pos (j : ℕ) : 0 < head j := zero_lt_one.trans_le (head_one _)

theorem head_telescope (j : ℕ) :
    1/(head j)^2 ≤ 2/head j - 2/head (j+1) := by
  have h := head_one j
  have hp := head_pos j
  rw [show head (j+1) = head j + 4 by unfold head; push_cast; ring]
  field_simp
  linarith

theorem bend_charge {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    {J j : ℕ} (hle : J ≤ j) :
    ‖bend (profile s) j‖ ≤ (bendCost s * (head J)^(-s.re)) *
                                (2/head j - 2/head (j+1)) := by
  have h1 : head J ≤ (↑(4*j+3 : ℕ) : ℝ) := by
    unfold head
    exact_mod_cast (by omega : 4*J+1 ≤ 4*j+3)
  have h2 := Real.rpow_le_rpow_of_nonpos (head_pos J) h1 (by linarith : -s.re ≤ 0)
  have hc := bendCost_nonneg s
  have hj := head_pos j
  have hn := head_pos J
  refine (bend_le hs hu j).trans ?_
  calc
    _ ≤ bendCost s / (head j)^2 * (head J)^(-s.re) :=
      mul_le_mul_of_nonneg_left h2 (by unfold head; positivity)
    _ = (bendCost s * (head J)^(-s.re)) * (1/(head j)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (head_telescope j) (by positivity)

theorem mix_prefix {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (J : ℕ)
    {K : ℕ} (hk : J ≤ K) :
    ‖mix J (profile s)‖ ≤ ‖mix K (profile s)‖ +
      (bendCost s * (head J)^(-s.re)) * (2/head J - 2/head K) := by
  induction K, hk using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    let z := mix K (profile s)
    let w := bend (profile s) K
    have ht : ‖z‖ ≤ ‖z+w‖ + ‖w‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (z+w) w
    have he : mix (K+1) (profile s) = z+w := sum_range_succ _ _
    rw [he]
    have hb := bend_charge hs hu hK
    change ‖w‖ ≤ _ at hb
    change _ ≤ ‖z‖ + _ at ih
    linarith only [ih,ht,hb]

theorem mix_decay {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) (J : ℕ) :
    ‖mix J (profile s)‖ ≤ (bendCost s * (head J)^(-s.re)) * (2/head J) := by
  have hl : Tendsto (fun K : ℕ => 4*K) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop n] with K hK
    omega
  have ht := (tendsto_rpow_atTop (by linarith : 0 < s.re)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hl)
  let C := bendCost s * (head J)^(-s.re)
  have h0 := (ht.const_div_atTop (6 * cap s)).add (tendsto_const_nhds (x := C * (2/head J)))
  rw [zero_add] at h0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds h0 ?_
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop 1] with K hK hp
  have hc := bendCost_nonneg s
  have hj := head_pos J
  have hk := head_pos K
  exact (mix_prefix hs hu J hK).trans <| add_le_add (comb_mix_le hs hu hz hp)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

end ShortGate

#print axioms ShortGate.head_telescope
#print axioms ShortGate.bend_charge
#print axioms ShortGate.mix_prefix
#print axioms ShortGate.mix_decay
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def pulse (s : ℂ) (v : ℝ) := if v ≤ 1 then (v:ℂ)^(-s)+s*v-1-s else 0
def pulseD (s : ℂ) (v : ℝ) := if v ≤ 1 then (v:ℂ)^(-s)-v else 0
def blend (N : ℕ) (f : ℝ → ℂ) (t : ℝ) := mix N (fun m => f (m*t))

theorem pulse_stop (s : ℂ) {v : ℝ} (hv : 1 ≤ v) : pulse s v = 0 := by
  rcases hv.eq_or_lt with h|h
  · rw [← h]
    simp [pulse]
  · exact if_neg h.not_ge

theorem pulseD_stop (s : ℂ) {v : ℝ} (hv : 1 ≤ v) : pulseD s v = 0 := by
  rcases hv.eq_or_lt with h|h
  · rw [← h]
    simp [pulseD]
  · exact if_neg h.not_ge

theorem pulse_deriv {s : ℂ} (hs : 1/2 ≤ s.re) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (pulse s) (-s/(v:ℂ) * pulseD s v) v := by
  let f := fun x : ℝ => (x:ℂ)^(-s)+s*x-1-s
  have h0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hm : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  have hd : HasDerivAt f (-s/(v:ℂ) * ((v:ℂ)^(-s)-v)) v := by
    have hp := hasDerivAt_ofReal_cpow_const hv.ne' (neg_ne_zero.mpr h0)
    have ht := (hasDerivAt_id' v).ofReal_comp.const_mul s
    apply (((hp.add ht).sub_const (1:ℂ)).sub_const s).congr_deriv
    rw [cpow_sub _ _ hm,cpow_one,ofReal_one]
    field_simp
    ring
  rcases lt_trichotomy v 1 with h|h|h
  · rw [pulseD,if_pos h.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact if_pos (le_of_lt hx)
  · subst v
    rw [pulseD_stop s le_rfl,mul_zero]
    have hl : HasDerivWithinAt (pulse s) 0 (Set.Iic 1) 1 := by
      have ht : HasDerivAt f 0 1 := by simpa using hd
      exact ht.hasDerivWithinAt.congr (fun y hy => if_pos (show y ≤ 1 from hy)) (if_pos le_rfl)
    have hr : HasDerivWithinAt (pulse s) 0 (Set.Ici 1) 1 :=
      (hasDerivAt_const (1:ℝ) (0:ℂ)).hasDerivWithinAt.congr
        (fun y hy => pulse_stop s hy) (pulse_stop s le_rfl)
    simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [pulseD_stop s h.le,mul_zero]
    apply (hasDerivAt_const v (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    exact pulse_stop s (le_of_lt hx)

theorem pulse_dilate {s : ℂ} (hs : 1/2 ≤ s.re) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) :
    HasDerivAt (fun x : ℝ => pulse s (m*x)) (-s/(t:ℂ)*pulseD s (m*t)) t := by
  have hm0 : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hd := pulse_deriv hs (mul_pos (Nat.cast_pos.mpr hm) ht)
  have hx := (hasDerivAt_id' t).const_mul (m:ℝ)
  apply (hd.scomp t hx).congr_deriv
  rw [real_smul,mul_one,ofReal_natCast,ofReal_mul,ofReal_natCast]
  field_simp

theorem blend_deriv {s : ℂ} (hs : 1/2 ≤ s.re) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (blend N (pulse s)) (-s/(t:ℂ)*blend N (pulseD s) t) t := by
  unfold blend mix
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have h1 := pulse_dilate hs ht (by omega : 0 < 4*j+1)
  have h2 := pulse_dilate hs ht (by omega : 0 < 4*j+2)
  have h3 := pulse_dilate hs ht (by omega : 0 < 4*j+3)
  apply ((h1.sub (h2.const_mul (2:ℂ))).add h3).congr_deriv
  unfold bend
  ring

end ShortGate

#print axioms ShortGate.pulse_deriv
#print axioms ShortGate.pulse_dilate
#print axioms ShortGate.blend_deriv
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

theorem full_cell (s : ℂ) {t : ℝ} (ht : 0 < t) {j : ℕ}
    (hl : (↑(4*j+3 : ℕ) : ℝ)*t ≤ 1) :
    bend (fun m => pulseD s (m*t)) j = (t:ℂ)^(-s) * bend (profile s) j := by
  have h1 : (↑(4*j+1 : ℕ) : ℝ)*t ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4*j+1 ≤ 4*j+3))
      ht.le) hl
  have h2 : (↑(4*j+2 : ℕ) : ℝ)*t ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4*j+2 ≤ 4*j+3))
      ht.le) hl
  unfold bend pulseD profile
  simp only [if_pos h1,if_pos h2,if_pos hl]
  simp only [ofReal_mul,mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) ht.le]
  push_cast
  ring

theorem full_cells (s : ℂ) {t : ℝ} (ht : 0 < t) {J : ℕ}
    (hl : (↑(4*J : ℕ) : ℝ)*t ≤ 1) :
    blend J (pulseD s) t = (t:ℂ)^(-s) * mix J (profile s) := by
  unfold blend mix
  rw [mul_sum]
  refine sum_congr rfl fun j hj => full_cell s ht ?_
  have hj' := mem_range.mp hj
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4*j+3 ≤ 4*J))
    ht.le) hl

theorem full_cells_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) {t : ℝ} (ht : 0 < t) {J : ℕ}
    (hl : (↑(4*J : ℕ) : ℝ)*t ≤ 1) (hg : 1 ≤ 4 * (head J * t)) :
    ‖blend J (pulseD s) t‖ ≤ 32 * bendCost s * t := by
  have hp := head_pos J
  have hc := bendCost_nonneg s
  have hw : (t * head J)^(-s.re) ≤ 4 := by
    have h1 : 1/4 ≤ t * head J := by nlinarith
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith : -s.re ≤ 0)).trans ?_
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/4),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 1/4)]
    norm_num
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hu.le).trans_eq
      (Real.rpow_one _)
  have hy : 2/head J ≤ 8*t := (div_le_iff₀ hp).mpr (by nlinarith)
  rw [full_cells s ht hl,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,neg_re]
  refine (mul_le_mul_of_nonneg_left (mix_decay hs hu hz J) (by positivity)).trans ?_
  calc
    _ = bendCost s * (t*head J)^(-s.re) * (2/head J) := by
      rw [Real.mul_rpow ht.le hp.le]; ring
    _ ≤ bendCost s * 4 * (8*t) := mul_le_mul
      (mul_le_mul_of_nonneg_left hw hc) hy (by positivity) (by positivity)
    _ = _ := by ring

theorem piece_charge {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    {t v : ℝ} (ht : 0 < t) (hv : 1 ≤ 4*v) (he : 1 ≤ v + 3*t) :
    ‖pulseD s v‖ ≤ 3*t*(4*‖s‖+1) := by
  by_cases hc : v ≤ 1
  · have hp : 0 < v := by linarith
    have hp' : 1 ≤ v⁻¹ := one_le_inv₀ hp |>.mpr hc
    have h1 : v⁻¹-1 ≤ 4*(3*t) := by
      rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hv ht.le]
    rw [pulseD,if_pos hc,cpow_neg,← inv_cpow_ofReal_nonneg hp.le,← ofReal_inv]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1:ℂ) _).trans ?_
    have h2 := power_step hs hu.le hp'
    have he' : ‖(1:ℂ)-v‖ = 1-v := by
      rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr hc)]
    rw [he']
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg s)]
  · rw [pulseD_stop s (lt_of_not_ge hc).le,norm_zero]
    positivity

end ShortGate

#print axioms ShortGate.full_cell
#print axioms ShortGate.full_cells_le
#print axioms ShortGate.piece_charge
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

theorem partial_cell_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    {t : ℝ} (ht : 0 < t) {J : ℕ} (hy : 1 ≤ (↑(4*J+4 : ℕ) : ℝ)*t)
    (hg : 1 ≤ 4 * (head J * t)) :
    ‖bend (fun m => pulseD s (m*t)) J‖ ≤ 12*t*(4*‖s‖+1) := by
  unfold head at hg
  push_cast at hy hg
  have h (m : ℕ) (hm : 4*J+1 ≤ m) : ‖pulseD s (m*t)‖ ≤ 3*t*(4*‖s‖+1) := by
    have hp : 4*(J:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hm
    have ht' := mul_le_mul_of_nonneg_right hp ht.le
    exact piece_charge hs hu ht (by linarith) (by linarith)
  unfold bend
  refine (norm_add_le _ _).trans <| (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [h (4*J+1) (by omega),h (4*J+2) (by omega),h (4*J+3) (by omega)]

theorem blend_last (s : ℂ) {N J : ℕ} (hJ : J < N) {t : ℝ} (ht : 0 < t)
    (hy : 1 ≤ (↑(4*J+4 : ℕ) : ℝ)*t) :
    blend N (pulseD s) t = blend J (pulseD s) t +
      bend (fun m => pulseD s (m*t)) J := by
  have h (m : ℕ) (hm : 4*J+4 ≤ m) : pulseD s (m*t) = 0 :=
    pulseD_stop s (hy.trans <| mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ht.le)
  unfold blend mix
  rw [← sum_range_succ]
  refine (sum_subset (range_mono (show J+1 ≤ N from hJ)) ?_).symm
  intro j _ hj
  rw [mem_range] at hj
  rw [bend,h _ (by omega),h _ (by omega),h _ (by omega)]
  ring

def pulseCost (s : ℂ) := 32*bendCost s + 12*(4*‖s‖+1)

theorem pulseCost_pos (s : ℂ) : 0 < pulseCost s := by
  have hc := bendCost_nonneg s
  unfold pulseCost
  positivity

theorem blend_D_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) {N : ℕ} (hN : 0 < N) {t : ℝ} (hl : 1/(N:ℝ) ≤ t) :
    ‖blend N (pulseD s) t‖ ≤ pulseCost s * t := by
  have hn : 0 < (N:ℝ) := by positivity
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  have hnt := (div_le_iff₀ hn).mp hl
  let J := ⌊1/(4*t)⌋₊
  have ha : (J:ℝ) ≤ 1/(4*t) := Nat.floor_le (by positivity)
  have hb : 1/(4*t) < (J:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at ha
  rw [div_lt_iff₀ (by positivity)] at hb
  have hJ : J < N := by
    by_contra! h
    have hl' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (N:ℝ) ≤ J) ht.le
    linarith
  have hx : (↑(4*J : ℕ) : ℝ)*t ≤ 1 := by push_cast; linarith
  have hy : 1 ≤ (↑(4*J+4 : ℕ) : ℝ)*t := by push_cast; linarith
  have hg : 1 ≤ 4 * (head J * t) := by
    unfold head
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) ht.le]
  rw [blend_last s hJ ht hy]
  refine (norm_add_le _ _).trans <|
    (add_le_add (full_cells_le hs hu hz ht hx hg) (partial_cell_le hs hu ht hy hg)).trans_eq ?_
  unfold pulseCost
  ring

end ShortGate

#print axioms ShortGate.partial_cell_le
#print axioms ShortGate.blend_last
#print axioms ShortGate.pulseCost_pos
#print axioms ShortGate.blend_D_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def scan (s : ℂ) (N n : ℕ) := blend N (pulse s) ((n:ℝ)/N)

theorem scan_stop (s : ℂ) {N : ℕ} (hN : 0 < N) : scan s N N = 0 := by
  have h (m : ℕ) (hm : 1 ≤ m) : pulse s (m:ℝ) = 0 := pulse_stop s (by exact_mod_cast hm)
  rw [scan,div_self (Nat.cast_ne_zero.mpr hN.ne')]
  unfold blend mix
  refine sum_eq_zero (fun j _ => ?_)
  simp only [bend,mul_one]
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]
  ring

theorem scan_step {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : 1 ≤ n) :
    ‖scan s N (n+1) - scan s N n‖ ≤ ‖s‖*pulseCost s / N := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let S := Set.Ici (1/(N:ℝ))
  let g := fun t : ℝ => -s/(t:ℂ)*blend N (pulseD s) t
  have ht : ∀ t ∈ S, 0 < t := fun _ h => lt_of_lt_of_le (by positivity : (0:ℝ) < 1/N) h
  have hd : ∀ t ∈ S, HasDerivWithinAt (blend N (pulse s)) (g t) S t :=
    fun t h => (blend_deriv hs N (ht t h)).hasDerivWithinAt
  have hb : ∀ t ∈ S, ‖g t‖ ≤ ‖s‖*pulseCost s := by
    intro t h
    have ht0 := ht t h
    unfold g
    rw [norm_mul,norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    refine (mul_le_mul_of_nonneg_left (blend_D_le hs hu hz hN h) (by positivity)).trans_eq ?_
    field_simp
  have h1 : (n:ℝ)/N ∈ S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) hp.le
  have h2 : (↑(n+1 : ℕ) : ℝ)/N ∈ S :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ n+1)) hp.le
  refine ((convex_Ici (1/(N:ℝ))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb h1 h2).trans_eq ?_
  rw [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,
    abs_of_pos (by positivity)]
  ring

def pile (N : ℕ) : ℝ := ∑ n ∈ Icc 1 (N-1), |(mertens n : ℝ)|

theorem pile_nonneg (N : ℕ) : 0 ≤ pile N := by
  unfold pile
  exact sum_nonneg fun i _ => abs_nonneg _

theorem scan_parts {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    (∑ n ∈ Icc 1 N, scan s N n * (μ n : ℂ)) =
    -∑ n ∈ Icc 1 (N-1), (scan s N (n+1)-scan s N n) * (mertens n : ℂ) := by
  have h := sum_Ioc_by_parts (scan s N) (fun n => (μ n : ℂ)) (show 0 < N from hN)
  have h0 : (μ 0 : ℂ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,
    scan_stop s hN,zero_mul,sum_range_one,h0,mul_zero,sub_zero,zero_sub] at h
  simpa only [mertens,Int.cast_sum] using h

theorem scan_pile {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, scan s N n * (μ n : ℂ)‖ ≤ (‖s‖*pulseCost s / N)*pile N := by
  rw [scan_parts hN,norm_neg,pile,mul_sum]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun n hn => ?_
  rw [norm_mul,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (scan_step hs hu hz hN (mem_Icc.mp hn).1) (abs_nonneg _)

end ShortGate

#print axioms ShortGate.scan_stop
#print axioms ShortGate.scan_step
#print axioms ShortGate.scan_parts
#print axioms ShortGate.scan_pile
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def channel (s : ℂ) (d M N n : ℕ) :=
  ∑ m ∈ Icc 1 M, pulse s ((↑(d*m : ℕ) : ℝ)*((n:ℝ)/N))

theorem channel_sum (s : ℂ) {d M N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hM : N ≤ M) :
    (∑ n ∈ Icc 1 N, (μ n : ℂ)*channel s d M N n) = pulse s ((d:ℝ)/N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  let f := fun k : ℕ => pulse s (d*(k:ℝ)/N)
  have h1 := undo (N := N) hn le_rfl f
  have hx : f 1 = pulse s ((d:ℝ)/N) := by simp [f]
  rw [← hx,← h1]
  refine sum_congr rfl fun n h => congrArg (fun z : ℂ => (μ n : ℂ)*z) ?_
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp h).1
  have hnr' := zero_lt_one.trans_le hnr
  have hm : ⌊(N:ℝ)/n⌋₊ ≤ M := by
    have hl := (Nat.floor_le (show 0 ≤ (N:ℝ)/n by positivity)).trans
      (div_le_self hp.le hnr)
    exact le_trans (by exact_mod_cast hl : ⌊(N:ℝ)/n⌋₊ ≤ N) hM
  let g := fun m : ℕ => pulse s ((↑(d*m : ℕ) : ℝ)*((n:ℝ)/N))
  calc
    _ = ∑ m ∈ Icc 1 ⌊(N:ℝ)/n⌋₊, g m := by
      refine (sum_subset (Icc_subset_Icc le_rfl hm) ?_).symm
      intro m hm' ho
      have hl := (mem_Icc.mp hm').1
      have hg : (N:ℝ)/n < m := by
        rw [← Nat.floor_lt (by positivity)]
        exact lt_of_not_ge fun he => ho (mem_Icc.mpr ⟨hl,he⟩)
      have ht := (div_lt_iff₀ hnr').mp hg
      refine pulse_stop s ?_
      rw [Nat.cast_mul,← mul_div_assoc,le_div_iff₀ hp,one_mul,mul_assoc]
      exact ht.le.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd))
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold g f
      congr 1
      push_cast
      ring

theorem scan_channels (s : ℂ) (N n : ℕ) : scan s N n =
    channel s 1 (4*N) N n - 3*channel s 2 (2*N) N n + 2*channel s 4 N N n := by
  unfold scan blend channel
  rw [mix_exact]
  simp only [one_mul]

theorem scan_invert (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, scan s N n * (μ n : ℂ)) =
      pulse s (1/(N:ℝ)) - 3*pulse s (2/(N:ℝ)) + 2*pulse s (4/(N:ℝ)) := by
  calc
    _ = (∑ n ∈ Icc 1 N, (μ n : ℂ)*channel s 1 (4*N) N n)
        - 3*(∑ n ∈ Icc 1 N, (μ n : ℂ)*channel s 2 (2*N) N n)
        + 2*(∑ n ∈ Icc 1 N, (μ n : ℂ)*channel s 4 N N n) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [scan_channels]
      ring
    _ = _ := by
      rw [channel_sum s (by decide : 1 ≤ 1) hN (by omega : N ≤ 4*N),
        channel_sum s (by decide : 1 ≤ 2) hN (by omega : N ≤ 2*N),
        channel_sum s (by decide : 1 ≤ 4) hN le_rfl]
      norm_num

end ShortGate

#print axioms ShortGate.channel_sum
#print axioms ShortGate.scan_channels
#print axioms ShortGate.scan_invert
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def pulseZ (s : ℂ) := (1-(2:ℂ)^(-s))*(1-2*(2:ℂ)^(-s))

theorem pulseZ_ne {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) : pulseZ s ≠ 0 := by
  have he : ‖(2:ℂ)^(-s)‖ = (2:ℝ)^(-s.re) := by
    simpa using norm_natCast_cpow_of_pos (by decide : 0 < 2) (-s)
  have h1 : ‖(2:ℂ)^(-s)‖ < 1 := by
    rw [he]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : 1 < ‖2*(2:ℂ)^(-s)‖ := by
    rw [norm_mul,Complex.norm_two,he,show (2:ℝ)*2^(-s.re) = 2^((1:ℝ)+ -s.re) by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  unfold pulseZ
  refine mul_ne_zero ?_ ?_
  · intro h
    rw [← sub_eq_zero.mp h,norm_one] at h1
    exact lt_irrefl _ h1
  · intro h
    rw [← sub_eq_zero.mp h,norm_one] at h2
    exact lt_irrefl _ h2

theorem pulse_axis (s : ℂ) {N : ℕ} (hN : 4 ≤ N) :
    (∑ n ∈ Icc 1 N, scan s N n * (μ n : ℂ)) = pulseZ s * (N:ℂ)^s + 3*s/N := by
  have hnr : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have he (u : ℝ) (hu : 0 ≤ u) (hl : u ≤ 4) :
      pulse s (u/N) = (u:ℂ)^(-s)*(N:ℂ)^s + s*((u:ℂ)/N)-1-s := by
    rw [pulse,if_pos (by rw [div_le_iff₀ hp];linarith),ofReal_div,
      div_cpow_ofReal_nonneg hu hp.le,ofReal_natCast]
    rw [show (N:ℂ)^(-s) = ((N:ℂ)^s)⁻¹ from cpow_neg _ _,div_inv_eq_mul]
  have h4 : (4:ℂ)^(-s) = (2:ℂ)^(-s)*(2:ℂ)^(-s) := by
    have ht := natCast_mul_natCast_cpow 2 2 (-s)
    norm_num at ht
    exact ht
  rw [scan_invert s (by omega : 1 ≤ N),he 1 (by norm_num) (by norm_num),
    he 2 (by norm_num) (by norm_num),he 4 (by norm_num) le_rfl]
  norm_num only [ofReal_one,ofReal_ofNat,one_cpow]
  rw [h4,pulseZ]
  ring

theorem pile_bound {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 4 ≤ N) :
    ‖pulseZ s‖ * (N:ℝ)^(s.re+1) ≤ ‖s‖*pulseCost s * pile N + 3*‖s‖ := by
  have hn : 0 < N := by omega
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have he := scan_pile hs hu hz hn
  rw [pulse_axis s hN] at he
  let z := pulseZ s*(N:ℂ)^s
  let w := (3:ℂ)*s/N
  have h0 : ‖z‖ ≤ ‖z+w‖ + ‖w‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z+w) w
  have hw : ‖w‖ = 3*‖s‖/N := by
    unfold w
    rw [norm_div,norm_mul,Complex.norm_ofNat,norm_natCast]
  have h1 := h0.trans (add_le_add he hw.le)
  unfold z at h1
  rw [norm_mul,norm_natCast_cpow_of_pos hn] at h1
  rw [Real.rpow_add hp,Real.rpow_one,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 hp.le).trans_eq (by field_simp)

end ShortGate

#print axioms ShortGate.pulseZ_ne
#print axioms ShortGate.pulse_axis
#print axioms ShortGate.pile_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def SparsePile : Prop :=
  ∀ b : ℝ, 1/2 < b → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ pile N ≤ (N:ℝ)^(b+1)

theorem zero_forces_pile {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0)
    {b : ℝ} (hb : 1/2 < b) (hl : b < s.re) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(b+1) < pile N := by
  have hu : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have hc := pulseCost_pos s
  have hz' : 0 < ‖pulseZ s‖ := norm_pos_iff.mpr (pulseZ_ne hs.le hu)
  let C := (‖s‖*pulseCost s+3*‖s‖)/‖pulseZ s‖
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hl)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 4,ht.eventually (eventually_gt_atTop C)] with N hN h
  change C < (N:ℝ)^(s.re-b) at h
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hp := zero_lt_one.trans_le h1
  have hq : 1 ≤ (N:ℝ)^(b+1) := Real.one_le_rpow h1 (by linarith)
  by_contra! hn
  unfold C at h
  rw [show s.re-b=s.re+1-(b+1) by ring,Real.rpow_sub hp,
    div_lt_div_iff₀ hz' (by positivity)] at h
  apply h.not_ge
  rw [mul_comm _ ‖pulseZ s‖,add_mul]
  exact (pile_bound hs.le hu hz hN).trans <| add_le_add
    (mul_le_mul_of_nonneg_left hn (by positivity)) (le_mul_of_one_le_right (by positivity) hq)

theorem RH_of_sparsePile (h : SparsePile) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs hz
  obtain ⟨b,hb,hl⟩ := exists_between hs
  obtain ⟨L,hL⟩ := eventually_atTop.1 (zero_forces_pile hs hz hb hl)
  obtain ⟨N,hN,hw⟩ := h b hb L
  exact (hL N hN).not_ge hw

theorem W_of_sparsePile (h : SparsePile) : W := W_of_RH (RH_of_sparsePile h)

#check SparsePile
#check pile_bound
#check RH_of_sparsePile
#check W_of_sparsePile

end ShortGate

#print axioms ShortGate.zero_forces_pile
#print axioms ShortGate.RH_of_sparsePile
#print axioms ShortGate.W_of_sparsePile
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def sampleM (k : ℕ) : ℝ := mertens k

theorem sample_zero : sampleM 0 = 0 := by simp [sampleM,mertens]

theorem pile_range {N : ℕ} (hN : 1 ≤ N) :
    pile N = ∑ k ∈ range N, |sampleM k| := by
  have he : Icc 1 (N-1) = Ico 1 N := by
    ext k
    rw [mem_Icc,mem_Ico]
    omega
  unfold pile
  rw [he,sum_Ico_eq_sub _ hN,sum_range_one]
  change _ - |sampleM 0| = _
  rw [sample_zero,abs_zero,sub_zero]
  rfl

theorem step_loss {N H : ℕ} (hm : H ≤ N) :
    (∑ k ∈ range N, ((N:ℝ)+H-k)*|sampleM (k-H)|) ≤
      ∑ k ∈ range N, ((N:ℝ)-k)*|sampleM k| := by
  let f := fun k : ℕ => ((N:ℝ)+H-k)*|sampleM (k-H)|
  have h := sum_range_add f H (N-H)
  rw [Nat.add_sub_of_le hm] at h
  have hz : (∑ k ∈ range H, f k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    unfold f
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hk).le,sample_zero,abs_zero,mul_zero]
  rw [hz,zero_add] at h
  calc
    _ = ∑ k ∈ range (N-H), f (H+k) := h
    _ = ∑ k ∈ range (N-H), ((N:ℝ)-k)*|sampleM k| := by
      refine sum_congr rfl fun k _ => ?_
      unfold f
      rw [Nat.add_sub_cancel_left,Nat.cast_add]
      ring
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N H)) ?_
      intro k hk _
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hk).le)) (abs_nonneg _)

theorem roll_triangle {N H : ℕ} (hN : 1 ≤ N) (hm : H ≤ N) :
    H*pile N ≤ 2*(N:ℝ)*(∑ k ∈ range N, |sampleM k - sampleM (k-H)|) := by
  have h : (∑ k ∈ range N, ((H:ℝ)*|sampleM k| + ((N:ℝ)-k)*|sampleM k|)) ≤
       (∑ k ∈ range N, (2*(N:ℝ)*|sampleM k-sampleM (k-H)| +
                             ((N:ℝ)+H-k)*|sampleM (k-H)|)) := by
    refine sum_le_sum fun k hk => ?_
    have ha : (k:ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp hk).le
    have hb : (H:ℝ) ≤ N := Nat.cast_le.mpr hm
    have hc := abs_sub_abs_le_abs_sub (sampleM k) (sampleM (k-H))
    have hd := mul_le_mul_of_nonneg_left hc
      (show (0:ℝ) ≤ N+H-k by linarith [Nat.cast_nonneg (α := ℝ) H])
    have he := mul_le_mul_of_nonneg_right
      (show (N:ℝ)+H-k ≤ 2*N by linarith [Nat.cast_nonneg (α := ℝ) k])
      (abs_nonneg (sampleM k - sampleM (k-H)))
    linarith only [hd,he]
  rw [pile_range hN,mul_sum,mul_sum]
  rw [sum_add_distrib,sum_add_distrib] at h
  linarith only [h,step_loss hm]

end ShortGate

#print axioms ShortGate.pile_range
#print axioms ShortGate.step_loss
#print axioms ShortGate.roll_triangle
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def rollEnergy (N H : ℕ) := ∑ k ∈ range N, (sampleM k - sampleM (k-H))^2

theorem roll_nonneg (N H : ℕ) : 0 ≤ rollEnergy N H :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem roll_cs (N H : ℕ) :
    (∑ k ∈ range N, |sampleM k - sampleM (k-H)|)^2 ≤ (N:ℝ)*rollEnergy N H := by
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
    (fun k => |sampleM k - sampleM (k-H)|)
  simpa [rollEnergy,sq_abs] using h

theorem roll_pile {N H : ℕ} (hN : 1 ≤ N) (hm : H ≤ N) :
    (H:ℝ)^2 * (pile N)^2 ≤ 4*(N:ℝ)^3*rollEnergy N H := by
  have hp := pile_nonneg N
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (roll_triangle hN hm) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (roll_cs N H) (sq_nonneg _)).trans_eq (by ring)

def SparseRoll : Prop :=
  ∀ e : ℝ, 0 < e → ∀ L : ℕ, ∃ N H : ℕ, L ≤ N ∧ 1 ≤ H ∧ H ≤ N ∧
      rollEnergy N H ≤ (H:ℝ)^2 * (N:ℝ)^e

theorem pile_of_roll (h : SparseRoll) : SparsePile := by
  intro b hb L
  let e := b-1/2
  have he : 0 < e := by unfold e; linarith
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 4))
  obtain ⟨N,H,hN,hH,hm,hw⟩ := h e he (max M L)
  have hn : 1 ≤ N := hH.trans hm
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hn)
  have hq : (0:ℝ) < H := by exact_mod_cast (show 0 < H from hH)
  have ht' : 4 ≤ (N:ℝ)^e := hM N (le_trans (le_max_left _ _) hN)
  refine ⟨N,le_trans (le_max_right _ _) hN,?_⟩
  have hh : (pile N)^2 ≤ ((N:ℝ)^(b+1))^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ)^2 by positivity)
    calc
      _ ≤ 4*(N:ℝ)^3*rollEnergy N H := roll_pile hn hm
      _ ≤ 4*(N:ℝ)^3*((H:ℝ)^2 * (N:ℝ)^e) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (N:ℝ)^e*(N:ℝ)^3*((H:ℝ)^2 * (N:ℝ)^e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (by positivity))
          (by positivity)
      _ = (H:ℝ)^2*((N:ℝ)^(b+1))^2 := by
        rw [show ((N:ℝ)^(b+1))^2 = (N:ℝ)^(3+e+e) by
          rw [pow_two,← Real.rpow_add hp]
          congr 1
          unfold e
          ring]
        rw [Real.rpow_add hp,Real.rpow_add hp,
          show (N:ℝ)^(3:ℝ) = (N:ℝ)^3 by simp]
        ring
  exact le_of_sq_le_sq hh (by positivity)

theorem RH_of_sparseRoll (h : SparseRoll) : RiemannHypothesis :=
  RH_of_sparsePile (pile_of_roll h)

theorem W_of_sparseRoll (h : SparseRoll) : W := W_of_RH (RH_of_sparseRoll h)

end ShortGate

#print axioms ShortGate.roll_cs
#print axioms ShortGate.roll_pile
#print axioms ShortGate.pile_of_roll
#print axioms ShortGate.RH_of_sparseRoll
#print axioms ShortGate.W_of_sparseRoll
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

open ArithmeticFunction

def band (k H : ℕ) := Ico (k-H+1) (k+1)

def crossBand (s : Finset ℕ) : ℤ :=
  ∑ n ∈ s, ∑ m ∈ s.erase n, μ n * μ m

def rollCross (N H : ℕ) : ℤ := ∑ k ∈ range N, crossBand (band k H)

theorem crossBand_sq (s : Finset ℕ) :
    (∑ n ∈ s, μ n)^2 = crossBand s + ∑ n ∈ s, (μ n)^2 := by
  rw [pow_two,sum_mul,crossBand,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum, pow_two]
  exact (sum_erase_add s (fun m => μ n * μ m) hn).symm

theorem band_sq_le (k H : ℕ) :
    (sampleM k - sampleM (k-H))^2 ≤ (crossBand (band k H):ℝ) + H := by
  have he : (∑ n ∈ band k H, μ n) = mertens k - mertens (k-H) :=
    sum_Ico_eq_sub _ (Nat.add_le_add_right (Nat.sub_le k H) 1)
  have hb : (∑ n ∈ band k H, (μ n)^2) ≤ (H:ℤ) := by
    calc
      _ ≤ ∑ _n ∈ band k H, (1:ℤ) := by
        refine sum_le_sum fun n _ => ?_
        have h := abs_moebius_le_one (n := n)
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ((band k H).card:ℤ) := by simp
      _ ≤ _ := by
        rw [band,Nat.card_Ico]
        exact_mod_cast (by omega : k+1-(k-H+1) ≤ H)
  have hc := (crossBand_sq (band k H)).le.trans (add_le_add le_rfl hb)
  rw [he] at hc
  unfold sampleM
  exact_mod_cast hc

theorem roll_cross_le (N H : ℕ) :
    rollEnergy N H ≤ (rollCross N H : ℝ) + (N:ℝ)*H := by
  have ht := sum_le_sum (s := range N) (fun k _ => band_sq_le k H)
  simpa [rollEnergy,rollCross,sum_add_distrib] using ht

end ShortGate

#print axioms ShortGate.crossBand_sq
#print axioms ShortGate.band_sq_le
#print axioms ShortGate.roll_cross_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

def SparseCross : Prop :=
  ∀ e : ℝ, 0 < e → ∀ L : ℕ, ∃ N H : ℕ, L ≤ N ∧ 1 ≤ H ∧ H ≤ N ∧
    (N:ℝ) ≤ H*(N:ℝ)^e ∧ (rollCross N H : ℝ) ≤ H*(N:ℝ)^(1+e)

theorem roll_of_cross (h : SparseCross) : SparseRoll := by
  intro e he L
  let u := e/3
  have hu : 0 < u := by unfold u; linarith
  have ht := (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 2))
  obtain ⟨N,H,hN,hH,hm,hx,hw⟩ := h u hu (max M L)
  have hn : 1 ≤ N := hH.trans hm
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hn)
  have hq : (0:ℝ) < H := by exact_mod_cast (show 0 < H from hH)
  have ht' : 2 ≤ (N:ℝ)^u := hM N (le_trans (le_max_left _ _) hN)
  rw [Real.rpow_add hp,Real.rpow_one] at hw
  refine ⟨N,H,le_trans (le_max_right _ _) hN,hH,hm,?_⟩
  calc
    _ ≤ (rollCross N H : ℝ) + (N:ℝ)*H := roll_cross_le _ _
    _ ≤ (N:ℝ)*H*((N:ℝ)^u+1) := by linarith only [hw]
    _ ≤ (H:ℝ)*(N:ℝ)^u*H*((N:ℝ)^u+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hq.le) (by positivity)
    _ ≤ (H:ℝ)*(N:ℝ)^u*H*((N:ℝ)^u*(N:ℝ)^u) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [ht']
    _ = (H:ℝ)^2 * (N:ℝ)^e := by
      have h3 : (N:ℝ)^e = (N:ℝ)^u*(N:ℝ)^u*(N:ℝ)^u := by
        rw [← Real.rpow_add hp,← Real.rpow_add hp]
        congr 1
        unfold u
        ring
      rw [h3]
      ring

theorem RH_of_sparseCross (h : SparseCross) : RiemannHypothesis :=
  RH_of_sparseRoll (roll_of_cross h)

theorem W_of_sparseCross (h : SparseCross) : W := W_of_RH (RH_of_sparseCross h)

#check SparseRoll
#check SparseCross
#check roll_pile
#check RH_of_sparseCross
#check W_of_sparseCross

end ShortGate

#print axioms ShortGate.roll_of_cross
#print axioms ShortGate.RH_of_sparseCross
#print axioms ShortGate.W_of_sparseCross
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Set

theorem circle_weight {r X R : ℝ} (hr : 0 < r) (hx : r ≤ X) (hR : X < R)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall 0 R))
    {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hi : ∀ z : ℂ, ‖z‖ ≤ r → ‖g z‖ ≤ C)
    (ho : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ D)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ X) :
    ‖g z‖ ≤ C * (X/r)^n + D * (X/R)^n := by
  have hX := hr.trans_le hx
  have hRp := hX.trans hR
  by_cases h : ‖z‖ ≤ r
  · refine (hi z h).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact le_mul_of_one_le_right hc (one_le_pow₀ ((one_le_div hr).mpr hx))
  let U := {u : ℂ | r ≤ ‖u‖} ∩ {u : ℂ | ‖u‖ ≤ R}
  have hs : IsClosed U :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hU : U ⊆ closedBall (0:ℂ) R := fun _ hu => mem_closedBall_zero_iff.mpr hu.2
  have hzU : z ∈ U := ⟨(not_le.mp h).le, hz.trans hR.le⟩
  let f := fun u : ℂ => g u / u^n
  have hdiff : DifferentiableOn ℂ f U :=
    (hg.mono hU).div (differentiableOn_id.pow n)
      (fun u hu => pow_ne_zero n (norm_pos_iff.mp (hr.trans_le hu.1)))
  have hdiff' : DiffContOnCl ℂ f U :=
    ⟨hdiff, by rw [hs.closure_eq]; exact hdiff.continuousOn⟩
  have hm : ‖f z‖ ≤ C/r^n + D/R^n := by
    refine norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall.subset hU)
      hdiff' ?_ (subset_closure hzU)
    intro w hw
    rw [show f w = g w / w^n from rfl, norm_div, norm_pow]
    rcases frontier_inter_subset _ _ hw with h₁ | h₂
    · have he : r = ‖w‖ := frontier_le_subset_eq continuous_const continuous_norm h₁.1
      rw [← he]
      exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (hi w he.ge)
        (by positivity)) (by positivity)
    · have he : ‖w‖ = R := frontier_le_subset_eq continuous_norm continuous_const h₂.2
      rw [he]
      exact le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right
        (ho w he.le) (by positivity))
  unfold f at hm
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (hr.trans_le hzU.1) n)] at hm
  calc
    _ ≤ (C/r^n + D/R^n) * ‖z‖^n := hm
    _ ≤ (C/r^n + D/R^n) * X^n := by gcongr
    _ = _ := by rw [div_pow, div_pow]; ring

theorem circle_bc {r R M : ℝ} (hr : 0 < r) (hR : r < R) (hM : 0 < M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 R)) (hg0 : g 0 = 0)
    (hm : ∀ w : ℂ, ‖w‖ < R → (g w).re ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ r) : ‖g z‖ ≤ 2 * M * r / (R-r) := by
  refine (borelCaratheodory_zero hM hg (fun w hw => hm w (mem_ball_zero_iff.mp hw))
    (hr.trans hR) (mem_ball_zero_iff.mpr (hz.trans_lt hR)) hg0).trans ?_
  exact div_le_div₀ (by positivity) (by gcongr) (sub_pos.mpr hR) (by gcongr)

#print axioms circle_weight
#print axioms circle_bc
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Set

theorem circle_shrink {X R A ε : ℝ} (hx : 1/2 ≤ X) (hR : X < R)
    (ha : 0 < A) (he : 0 < ε) :
    ∃ K : ℝ, ∀ {T : ℝ}, 1 ≤ T → ∀ {g : ℂ → ℂ},
      DifferentiableOn ℂ g (ball 0 R) → g 0 = 0 →
      (∀ w : ℂ, ‖w‖ < 1/2 → (g w).re ≤ A) →
      (∀ w : ℂ, ‖w‖ < R → (g w).re ≤ A + 2*Real.log T) →
      ∀ z : ℂ, ‖z‖ ≤ X → ‖g z‖ ≤ K + ε * Real.log T := by
  let Y := (X+R)/2
  have hY : X < Y := by unfold Y; linarith
  have hYr : Y < R := by unfold Y; linarith
  have hX : 0 < X := by linarith
  have hyp : 0 < Y := hX.trans hY
  let B := 2*Y/(R-Y)
  have hB : 0 < B := div_pos (by positivity) (sub_pos.mpr hYr)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(2*B) by positivity)
    ((div_lt_one hyp).mpr hY)
  have hn' : 2*B*(X/Y)^n ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*B)).mp hn).le
  refine ⟨2*A * (X/(1/4))^n + A*B*(X/Y)^n, ?_⟩
  intro T ht g hg hg0 hi ho z hz
  have hl := Real.log_nonneg ht
  have hbig : 0 < A + 2*Real.log T := by positivity
  have hi' : ∀ w : ℂ, ‖w‖ ≤ 1/4 → ‖g w‖ ≤ 2*A := by
    intro w hw
    have ht' : DifferentiableOn ℂ g (ball 0 (1/2)) :=
      hg.mono (ball_subset_ball (hx.trans hR.le))
    refine (circle_bc (by norm_num : (0:ℝ) < 1/4) (by norm_num) ha ht' hg0 hi w hw).trans_eq ?_
    ring
  have ho' : ∀ w : ℂ, ‖w‖ ≤ Y → ‖g w‖ ≤ (A + 2*Real.log T)*B := by
    intro w hw
    refine (circle_bc hyp hYr hbig hg hg0 ho w hw).trans_eq ?_
    unfold B
    ring
  refine (circle_weight (by norm_num : (0:ℝ) < 1/4) (by linarith) hY
    (hg.mono (closedBall_subset_ball hYr)) (by positivity) (by positivity) hi' ho' n hz).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hn' hl]

#print axioms circle_shrink
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Set

theorem disk_small_loss {X R A ε : ℝ} (hx : 1/2 ≤ X) (hR : X < R)
    (ha : 0 < A) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball 0 R) → (∀ z ∈ ball (0:ℂ) R, f z ≠ 0) →
      (∀ w : ℂ, ‖w‖ < 1/2 → ‖f w‖ ≤ Real.exp A * ‖f 0‖) →
      (∀ w : ℂ, ‖w‖ < R → ‖f w‖ ≤ Real.exp A * T^2 * ‖f 0‖) →
      ∀ z : ℂ, ‖z‖ ≤ X → ‖f 0‖ ≤ K * T^ε * ‖f z‖ := by
  obtain ⟨K, hk⟩ := circle_shrink hx hR ha he
  refine ⟨Real.exp K, Real.exp_pos K, ?_⟩
  intro T ht f hd hn hi ho z hz
  have hp := zero_lt_one.trans_le ht
  have hh : InnerProductSpace.HarmonicOnNhd (fun w => Real.log ‖f w‖) (ball (0:ℂ) R) :=
    fun w hw => (hd.analyticOnNhd isOpen_ball w hw).harmonicAt_log_norm (hn w hw)
  obtain ⟨F, hF, hf⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hf' (w : ℂ) (hw : ‖w‖ < R) : (F w).re = Real.log ‖f w‖ :=
    hf (mem_ball_zero_iff.mpr hw)
  have hp' (w : ℂ) (hw : ‖w‖ < R) : 0 < ‖f w‖ :=
    norm_pos_iff.mpr (hn w (mem_ball_zero_iff.mpr hw))
  have h0 : ‖(0:ℂ)‖ < R := by rw [norm_zero]; linarith
  have hf0 := hp' 0 h0
  have hfz := hp' z (hz.trans_lt hR)
  let g (w : ℂ) := F w - F 0
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    hF.differentiableOn.sub (differentiableOn_const _)
  have hgi (w : ℂ) (hw : ‖w‖ < 1/2) : (g w).re ≤ A := by
    have hw' := hw.trans_le (hx.trans hR.le)
    have hi' := Real.log_le_log (hp' w hw') (hi w hw)
    rw [Real.log_mul (Real.exp_pos _).ne' hf0.ne', Real.log_exp] at hi'
    unfold g
    rw [sub_re, hf' w hw', hf' 0 h0]
    linarith
  have hgo (w : ℂ) (hw : ‖w‖ < R) : (g w).re ≤ A + 2*Real.log T := by
    have ho' := Real.log_le_log (hp' w hw) (ho w hw)
    rw [Real.log_mul (by positivity) hf0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow] at ho'
    unfold g
    rw [sub_re, hf' w hw, hf' 0 h0]
    push_cast at ho'
    linarith
  have hh' := (abs_le.mp ((abs_re_le_norm (g z)).trans
    (hk ht hg (sub_self _) hgi hgo z hz))).1
  unfold g at hh'
  rw [sub_re, hf' z (hz.trans_lt hR), hf' 0 h0] at hh'
  rw [← Real.log_le_log_iff hf0 (by positivity), Real.log_mul (by positivity) hfz.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hp]
  linarith

#print axioms disk_small_loss
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius

theorem regularZeta_center_wide {w : ℂ} (hw : w.re = 2) :
    ‖w-1‖ ≤ dirMajor 2 * ‖regularZeta w‖ := by
  have hs : 1 < w.re := by linarith
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  have hu : ‖LSeries ↗μ w‖ ≤ dirMajor 2 := by
    apply bounded_dir_series (by norm_num) hw.ge
    intro n
    norm_cast
    exact abs_moebius_le_one
  have h1 : w ≠ 1 := by rintro rfl; norm_num at hw
  rw [regularZeta_eq (ne_zero_of_one_lt_re hs) h1, norm_mul]
  have hmul : 1 ≤ dirMajor 2 * ‖riemannZeta w‖ := by
    calc
      1 = ‖LSeries ↗μ w‖ * ‖riemannZeta w‖ := by rw [mul_comm, ← norm_mul, he, norm_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  calc
    _ ≤ ‖w-1‖ * (dirMajor 2 * ‖riemannZeta w‖) :=
      le_mul_of_one_le_right (norm_nonneg _) hmul
    _ = _ := by ring

theorem center_translate {w u : ℂ} (hw : w.re = 2) (hu : ‖u‖ < 2) :
    ‖w+u-1‖ ≤ 3 * dirMajor 2 * ‖regularZeta w‖ := by
  have hm : 1 ≤ ‖w-1‖ := by
    have h := re_le_norm (w-1)
    rw [sub_re, one_re, hw] at h
    linarith
  rw [show w+u-1 = w-1+u by ring]
  linarith [norm_add_le (w-1) u, regularZeta_center_wide hw]

theorem center_inner {w u : ℂ} (hw : w.re = 2) (hu : ‖u‖ < 1/2) :
    ‖regularZeta (w+u)‖ ≤ 3 * dirMajor 2 * dirMajor (3/2) * ‖regularZeta w‖ := by
  have h : 3/2 ≤ (w+u).re := by
    rw [add_re, hw]
    linarith [(abs_le.mp (abs_re_le_norm u)).1]
  have hn : w + u ≠ 1 := by intro he; rw [he, one_re] at h; norm_num at h
  rw [regularZeta_eq (ne_zero_of_re_pos (by linarith)) hn, norm_mul]
  calc
    _ ≤ (3 * dirMajor 2 * ‖regularZeta w‖) * dirMajor (3/2) :=
      mul_le_mul (center_translate hw (by linarith : ‖u‖ < 2)) (zeta_major (by norm_num) h)
        (norm_nonneg _) (by have := dirMajor_pos 2; positivity)
    _ = _ := by ring

#print axioms regularZeta_center_wide
#print axioms center_inner
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Metric Set

def Mright (s : ℂ) := (s-1) / regularZeta s

theorem Mright_diff {b : ℝ} (hb : 0 ≤ b) (hr : RightFree b)
    {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ Mright s :=
  (differentiableAt_id.sub_const _).div
    (regularZeta_diff (ne_zero_of_re_pos (hb.trans_lt hs))) (regularZeta_free hb hr hs)

theorem Mright_growth {b σ ε : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ ≤ 3/2) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
      ‖Mright s‖ ≤ C * stripBase s.im ^ ε := by
  let R := 2 - (σ+b)/2
  have hR' : 2-σ < R := by unfold R; linarith
  have hR2 : R < 2 := by unfold R; linarith
  have hp := dirMajor_pos 2
  have hp' := dirMajor_pos (3/2)
  let A := 3 * dirMajor 2 * dirMajor (3/2) + 100 * dirMajor 2 * dirMajor 2
  have ha : 0 < A := by unfold A; positivity
  have ha' : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  obtain ⟨K, hK, hk⟩ := disk_small_loss (by linarith : 1/2 ≤ 2-σ) hR' ha he
  refine ⟨3 * dirMajor 2 * K, by positivity, ?_⟩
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
  have hi (u : ℂ) (h : ‖u‖ < 1/2) : ‖f u‖ ≤ Real.exp A * ‖f 0‖ := by
    unfold f
    rw [add_zero]
    refine (center_inner hw h).trans (mul_le_mul_of_nonneg_right (le_trans ?_ ha') (norm_nonneg _))
    exact le_add_of_nonneg_right (by positivity)
  have ho (u : ℂ) (h : ‖u‖ < R) :
      ‖f u‖ ≤ Real.exp A * stripBase w.im ^ 2 * ‖f 0‖ := by
    unfold f
    rw [add_zero]
    refine (zeta_disk_upper hw (h.trans hR2)
      (hb.trans (hlow u (mem_ball_zero_iff.mpr h)).le)).trans ?_
    calc
      _ ≤ 100 * dirMajor 2 * stripBase w.im ^ 2 * (dirMajor 2 * ‖regularZeta w‖) :=
        le_mul_of_one_le_right (by positivity) (regularZeta_center hw)
      _ = (100 * dirMajor 2 * dirMajor 2) * stripBase w.im ^ 2 * ‖regularZeta w‖ := by ring
      _ ≤ _ := by
        gcongr
        exact (le_add_of_nonneg_left (by positivity)).trans ha'
  have he' := hk (stripBase_one w.im) hdif (fun u h => regularZeta_free (by linarith : 0 ≤ b)
    hr (hlow u h)) hi ho z hz
  have hwz : w+z = s := by unfold z; ring
  unfold f at he'
  rw [add_zero, hwz, hwi] at he'
  have hc := center_translate hw (show ‖z‖ < 2 by linarith)
  rw [hwz] at hc
  have hs0 := norm_pos_iff.mpr (regularZeta_free (by linarith : 0 ≤ b) hr (hl.trans_le hs))
  rw [Mright, norm_div, div_le_iff₀ hs0]
  calc
    _ ≤ 3 * dirMajor 2 * ‖regularZeta w‖ := hc
    _ ≤ 3 * dirMajor 2 * (K * stripBase s.im ^ ε * ‖regularZeta s‖) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by ring

#print axioms Mright_diff
#print axioms Mright_growth
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Set Filter Complex MeasureTheory

variable (f : ℕ → ℤ) (F : ℂ → ℂ)

def ordTerm (d : ℕ) (N : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (f n : ℂ) * (((((n:ℝ)/N:ℝ):ℂ) ^ (-line 2 t)) * smoothK d (line 2 t))

def ordIntegrand (d : ℕ) (N : ℝ) (s : ℂ) :=
  (N:ℂ)^s * (smoothK d s * F s)

def ordSum (d : ℕ) (N : ℝ) : ℂ :=
  ∑' n : ℕ, (f n : ℂ) * smoothCut d (n/N)

theorem ordTerm_cont (d : ℕ) (N : ℝ) (n : ℕ) : Continuous (ordTerm f d N n) := by
  have hl : Continuous (line 2) := by unfold line; fun_prop
  have he : Continuous (fun t => smoothK d (line 2 t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (smoothK_diff d (by rw [line_re]; norm_num : 0 < (line 2 t).re)).continuousAt.comp hl.continuousAt
  have hc : Continuous (fun t => ((((n:ℝ)/N:ℝ):ℂ) ^ (-line 2 t))) :=
    hl.neg.const_cpow (.inr fun t => neg_ne_zero.mpr (ne_zero_of_re_pos
      (by rw [line_re]; norm_num : 0 < (line 2 t).re)))
  exact (hc.mul he).const_mul _

theorem ordTerm_eq (d : ℕ) {N : ℝ} (hN : 0 < N) (n : ℕ) (t : ℝ) :
    ordTerm f d N n t =
      ((N:ℂ)^(line 2 t) * smoothK d (line 2 t)) *
        (1/(n:ℂ)^(line 2 t) * (f n : ℂ)) := by
  rw [ordTerm, ofReal_div, cpow_neg, div_cpow_ofReal_nonneg (Nat.cast_nonneg _) hN.le,
    ofReal_natCast, inv_div, div_eq_mul_inv, one_div]
  ring

variable (hf : ∀ n, |(f n : ℝ)| ≤ 1)

include hf in
theorem ord_line2_bound (t : ℝ) (n : ℕ) :
    ‖1/(n:ℂ)^(line 2 t) * (f n : ℂ)‖ ≤ 1 / (n:ℝ)^(2:ℝ) := by
  rw [norm_mul, norm_div, norm_one, norm_natCast_cpow_of_re_ne_zero n
    (by rw [line_re]; norm_num : (line 2 t).re ≠ 0), line_re, ← ofReal_intCast,
    norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (hf _)

variable (he : ∀ s : ℂ, 1 < s.re → F s = ∑' n : ℕ, 1/(n:ℂ)^s * (f n : ℂ))

include hf he in
theorem ordTerm_sum (d : ℕ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    HasSum (fun n => ordTerm f d N n t) (ordIntegrand F d N (line 2 t)) := by
  have ht : 1 < (line 2 t).re := by rw [line_re]; norm_num
  have hs : Summable (fun n : ℕ => 1/(n:ℂ)^(line 2 t) * (f n : ℂ)) :=
    Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2))
      (ord_line2_bound f hf t)
  simp_rw [ordTerm_eq f d hN]
  rw [ordIntegrand, he _ ht, ← mul_assoc]
  exact hs.hasSum.mul_left _

include hf in
theorem ordTerm_bound (d : ℕ) {N : ℝ} (hN : 0 < N) (n : ℕ) (t : ℝ) :
    ‖ordTerm f d N n t‖ ≤
      (1/(n:ℝ)^(2:ℝ)) * (N^(2:ℝ) * ‖smoothK d (line 2 t)‖) := by
  rw [ordTerm_eq f d hN, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hN, line_re, mul_comm]
  exact mul_le_mul_of_nonneg_right (ord_line2_bound f hf t n) (by positivity)

include hf he in
theorem ordTerm_int_sum {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) :
    HasSum (fun n => ∫ t : ℝ, ordTerm f d N n t) (∫ t : ℝ, ordIntegrand F d N (line 2 t)) := by
  refine hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) (t : ℝ) => (1/(n:ℝ)^(2:ℝ)) * (N^(2:ℝ) * ‖smoothK d (line 2 t)‖))
    (fun n => (ordTerm_cont f d N n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (ordTerm_bound f hf d hN n)) ?_ ?_ (Eventually.of_forall (ordTerm_sum f F hf he d hN))
  · exact Eventually.of_forall fun t =>
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)).mul_right _
  · simp_rw [tsum_mul_right]
    exact ((smoothK_int hd).norm.const_mul _).const_mul _

include hf he in
theorem ordSum_integral (h0 : f 0 = 0) {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) :
    ordSum f d N = (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ordIntegrand F d N (line 2 t)) := by
  rw [← (ordTerm_int_sum f F hf he hd hN).tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl|hn
  · simp [ordTerm,h0]
  have hx : 0 < (n:ℝ)/N := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hN
  simp only [ordTerm, integral_const_mul]
  rw [← smoothCut_inv hd hx]
  simp only [real_smul]
  ring

#print axioms ordTerm_int_sum
#print axioms ordSum_integral
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Set Filter MeasureTheory Complex
open scoped Topology Interval

theorem ord_int {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => stripBase t ^ (-p)) := by
  simpa only [stripBase, Real.norm_eq_abs] using (integrable_one_add_norm
    (μ := (volume : Measure ℝ)) (r := p) (by simpa using hp))

theorem ord_line_int {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ} {a C : ℝ}
    (hd : ∀ z : ℂ, z.re = a → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C * stripBase z.im ^ (-p)) :
    Integrable (fun t : ℝ => f (line a t)) := by
  have hc : Continuous (fun t : ℝ => f (line a t)) := by
    have hl : Continuous (line a) := by unfold line; fun_prop
    exact continuous_iff_continuousAt.mpr fun t =>
      (hd (line a t) (line_re a t)).continuousAt.comp hl.continuousAt
  refine ((ord_int hp).const_mul C).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa only [line_im] using hb (line a t) (line_re a t)

theorem ord_edge_limit {p : ℝ} (he : 1 < p) {a b C : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * stripBase z.im ^ (-p))
    (g : ℝ → ℝ) (hg : ∀ t, stripBase (g t) = stripBase t) :
    Tendsto (fun t => ∫ x in a..b, f (line x (g t))) atTop (𝓝 0) := by
  have ht : Tendsto stripBase atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact Eventually.of_forall fun t => by
      change t ≤ 1 + |t|
      linarith [le_abs_self t]
  have hc : Tendsto (fun t : ℝ => C * stripBase t ^ (-p) * |b-a|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      (((tendsto_rpow_neg_atTop (zero_lt_one.trans he)).comp ht).const_mul C).mul_const |b-a|
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun t => ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [uIoc_of_le hab] at hx
  have he := hb (line x (g t)) (by rw [line_re]; exact hx.1.le)
    (by rw [line_re]; exact hx.2)
  rwa [line_im, hg] at he

theorem ord_vertical_shift {p : ℝ} (hp : 1 < p) {a b C : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * stripBase z.im ^ (-p)) :
    (∫ t : ℝ, f (line b t)) = ∫ t : ℝ, f (line a t) := by
  have ha' := ord_line_int hp (a := a) (f := f) (C := C)
    (fun z h => hd z h.ge (h.le.trans hab)) (fun z h => hb z h.ge (h.le.trans hab))
  have hb' := ord_line_int hp (a := b) (f := f) (C := C)
    (fun z h => hd z (hab.trans h.ge) h.le) (fun z h => hb z (hab.trans h.ge) h.le)
  have ht := ((ord_edge_limit hp hab hb (fun t => -t) (fun _ => by simp [stripBase])).sub
    (ord_edge_limit hp hab hb (fun t => t) (fun _ => rfl))).add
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

#print axioms ord_int
#print axioms ord_vertical_shift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory

def powerStep (x : ℝ) (s : ℂ) :=
  ((↑(x+1) : ℂ)^(s+1) - (x:ℂ)^(s+1))

theorem powerStep_small {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 ≤ s.re)
    (hu : s.re ≤ 2) : ‖powerStep x s‖ ≤ 3 * (x+1)^s.re * stripBase s.im := by
  let S := Set.Icc x (x+1)
  have h1 : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have hd : ∀ t ∈ S, HasDerivWithinAt (fun u : ℝ => (u:ℂ)^(s+1))
      ((s+1)*(t:ℂ)^s) S t := by
    intro t ht
    simpa only [add_sub_cancel_right] using
      (hasDerivAt_ofReal_cpow_const (hx.trans_le ht.1).ne' h1).hasDerivWithinAt (s := S)
  have hn : ‖s+1‖ ≤ 3 * stripBase s.im := by
    have h := norm_add_le s (1:ℂ)
    rw [norm_one] at h
    linarith [strip_norm hs hu, stripBase_one s.im]
  have ht := stripBase_pos s.im
  have hb : ∀ t ∈ S, ‖(s+1)*(t:ℂ)^s‖ ≤ 3 * stripBase s.im * (x+1)^s.re := by
    intro t h
    have hp := hx.trans_le h.1
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hp]
    exact mul_le_mul hn (Real.rpow_le_rpow hp.le h.2 hs) (by positivity) (by positivity)
  have hxx : x ≤ x+1 := by linarith
  refine ((convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (Set.left_mem_Icc.mpr hxx) (Set.right_mem_Icc.mpr hxx)).trans_eq ?_
  rw [add_sub_cancel_left,norm_one]
  ring

theorem powerStep_large {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖powerStep x s‖ ≤ 3 * (x+1)^s.re * (x+1) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < x+1),
      norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
  have hh := Real.rpow_le_rpow hx.le (by linarith : x ≤ x+1)
    (by linarith : 0 ≤ s.re+1)
  rw [Real.rpow_add_one (by positivity : x+1 ≠ 0)] at hh ⊢
  linarith [show 0 ≤ (x+1)^s.re * (x+1) by positivity]

theorem powerStep_bound {x a : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 ≤ s.re)
    (hu : s.re ≤ 2) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖powerStep x s‖ ≤ 3 * (x+1)^(s.re+a) * stripBase s.im ^ (1-a) := by
  have hp := stripBase_pos s.im
  rw [Real.rpow_add (by positivity : 0 < x+1)]
  rcases le_total (stripBase s.im) (x+1) with h|h
  · refine (powerStep_small hx hs hu).trans ?_
    calc
      _ = 3 * ((x+1)^s.re * stripBase s.im ^ a) * stripBase s.im ^ (1-a) := by
        rw [mul_assoc 3 ((x+1)^s.re * _), mul_assoc ((x+1)^s.re), ← Real.rpow_add hp, show a+(1-a) = 1 by ring, Real.rpow_one, mul_assoc]
      _ ≤ _ := by gcongr
  · refine (powerStep_large hx hs).trans ?_
    calc
      _ = 3 * ((x+1)^s.re * (x+1) ^ a) * (x+1) ^ (1-a) := by
        rw [mul_assoc 3 ((x+1)^s.re * _), mul_assoc ((x+1)^s.re), ← Real.rpow_add (by positivity : 0 < x+1), show a+(1-a) = 1 by ring,
          Real.rpow_one, mul_assoc]
      _ ≤ _ := by gcongr

#print axioms powerStep_small
#print axioms powerStep_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory

def ordStep (F : ℂ → ℂ) (x : ℝ) (s : ℂ) :=
  powerStep x s * (smoothK 1 s * F s)

theorem ordStep_diff {F : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hf : DifferentiableAt ℂ F s)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℂ (ordStep F x) s := by
  have h1 := (differentiableAt_id (𝕜 := ℂ) (x := s)).add_const (1:ℂ)
  exact ((h1.const_cpow (.inl (ofReal_ne_zero.mpr (by positivity : x+1 ≠ 0)))).sub
    (h1.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne')))).mul ((smoothK_diff 1 hs).mul hf)

theorem ordStep_bound {F : ℂ → ℂ} {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re ≤ 2)
    {x C e : ℝ} (hx : 0 < x) (hc : 0 < C) (he : 0 < e) (he' : 2*e ≤ 1)
    (hf : ‖F s‖ ≤ C * stripBase s.im ^ e) :
    ‖ordStep F x s‖ ≤ (3 * (x+1)^(s.re+2*e) * (smoothC 1 * C)) *
      stripBase s.im ^ (-(1+e)) := by
  let T := stripBase s.im
  let X := (x+1)^(s.re+2*e)
  have ht := stripBase_pos s.im
  have hT : 0 < T := ht
  have hX : 0 < X := by unfold X; positivity
  have hK : ‖smoothK 1 s‖ * T^2 ≤ smoothC 1 := smoothK_bound 1 hs
  have hpow : T^(1-2*e) * T^e = T^2 * T^(-(1+e)) := by
    rw [← Real.rpow_add hT, ← Real.rpow_natCast T 2, ← Real.rpow_add hT]
    congr 1
    push_cast
    ring
  rw [ordStep, norm_mul, norm_mul]
  calc
    _ ≤ 3 * X * T^(1-2*e) * (‖smoothK 1 s‖ * (C * T^e)) :=
      mul_le_mul (powerStep_bound hx (by linarith) hu (by positivity) he')
        (mul_le_mul_of_nonneg_left hf (norm_nonneg _)) (by positivity) (by positivity)
    _ = 3 * X * (‖smoothK 1 s‖ * T^2 * C) * T^(-(1+e)) := by
      linear_combination (3 * X * ‖smoothK 1 s‖ * C) * hpow
    _ ≤ (3 * X * (smoothC 1 * C)) * T^(-(1+e)) := by gcongr

theorem ordStep_shift {F : ℂ → ℂ} {σ C e : ℝ} (hs : 1/2 ≤ σ) (hu : σ ≤ 2)
    (hc : 0 < C) (he : 0 < e) (he' : 2*e ≤ 1)
    (hd : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ F z)
    (hf : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → ‖F z‖ ≤ C * stripBase z.im ^ e)
    {x : ℝ} (hx : 0 < x) :
    ‖∫ t : ℝ, ordStep F x (line 2 t)‖ ≤
      (3 * (x+1)^(σ+2*e) * (smoothC 1 * C)) * ∫ t : ℝ, stripBase t ^ (-(1+e)) := by
  have hp : 1 < 1 + e := by linarith
  have hK := smoothC_pos 1
  have hi : (∫ t : ℝ, ordStep F x (line 2 t)) = ∫ t : ℝ, ordStep F x (line σ t) := by
    refine ord_vertical_shift hp (C := 3 * (x+1)^(2+2*e) * (smoothC 1 * C)) hu
      (fun z hl hr => ordStep_diff (by linarith) (hd z hl hr) hx) ?_
    intro z hl hr
    have ht := stripBase_pos z.im
    refine (ordStep_bound (hs.trans hl) hr hx hc he he' (hf z hl hr)).trans ?_
    have h : 1 ≤ x+1 := by linarith
    gcongr
  rw [hi, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ord_int hp).const_mul _) (Filter.Eventually.of_forall ?_)
  intro t
  have ht := line_re σ t
  simpa only [ht, line_im] using
    ordStep_bound (hs.trans ht.ge) (ht.le.trans hu) hx hc he he'
      (hf (line σ t) ht.ge (ht.le.trans hu))

#print axioms ordStep_diff
#print axioms ordStep_bound
#print axioms ordStep_shift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory Finset

theorem ord_finite (f : ℕ → ℤ) {X N : ℕ} (hx : 0 < X) (hn : N ≤ X) (hu : X ≤ N+1) :
    (X:ℂ) * ordSum f 1 (X:ℝ) = ∑ n ∈ range (N+1), (f n : ℂ) * ((X:ℂ)-n) := by
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have he (n : ℕ) (h : n ∉ range (N+1)) : (f n:ℂ)*smoothCut 1 (n/(X:ℝ)) = 0 := by
    have ht : (X:ℝ) ≤ n := by exact_mod_cast hu.trans (le_of_not_gt (mt mem_range.mpr h))
    have hh := sub_nonpos.mpr ((one_le_div hp).mpr ht)
    rw [smoothCut, pow_one, max_eq_right hh, ofReal_zero, mul_zero]
  rw [ordSum, tsum_eq_sum he, mul_sum]
  · refine sum_congr rfl fun n h => ?_
    have ht : (n:ℝ) ≤ X := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp h)).trans hn
    have hh := sub_nonneg.mpr ((div_le_one hp).mpr ht)
    rw [smoothCut, pow_one, max_eq_left hh, ofReal_sub, ofReal_div, ofReal_one,
        ofReal_natCast, ofReal_natCast]
    have hn' : (X:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    field_simp

theorem ord_exact (f : ℕ → ℤ) {N : ℕ} (hn : 0 < N) :
    ((∑ n ∈ range (N+1), f n : ℤ) : ℂ) =
      (↑((N:ℝ)+1) : ℂ)*ordSum f 1 ((N:ℝ)+1) - (↑(N:ℝ) : ℂ)*ordSum f 1 N := by
  rw [← Nat.cast_add_one, ofReal_natCast, ofReal_natCast,
    ord_finite f (Nat.succ_pos N) (Nat.le_succ N) le_rfl, ord_finite f hn le_rfl (Nat.le_succ N),
    ← sum_sub_distrib, Int.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  push_cast
  ring

theorem ord_int_line {F : ℂ → ℂ} {C : ℝ}
    (hd : ∀ z : ℂ, z.re = 2 → DifferentiableAt ℂ F z)
    (hb : ∀ z : ℂ, z.re = 2 → ‖F z‖ ≤ C) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => ordIntegrand F 1 x (line 2 t)) := by
  refine line_int (C := x^(2:ℝ) * (smoothC 1 * C)) (f := ordIntegrand F 1 x) ?_ ?_
  · intro s hs
    exact (differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))).mul
      ((smoothK_diff 1 (by linarith : 0 < s.re)).mul (hd s hs))
  · intro s hs
    have h : ‖F s‖ ≤ C * stripBase s.im ^ (0:ℕ) := by simpa using hb s hs
    rw [ordIntegrand, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (strip_major (by linarith) h) (by positivity)

theorem ord_integral (f : ℕ → ℤ) (F : ℂ → ℂ)
    (hf : ∀ n, |(f n : ℝ)| ≤ 1) (h0 : f 0 = 0)
    (he : ∀ s : ℂ, 1 < s.re → F s = ∑' n : ℕ, 1/(n:ℂ)^s * (f n : ℂ))
    {C : ℝ} (hd : ∀ z : ℂ, z.re = 2 → DifferentiableAt ℂ F z)
    (hb : ∀ z : ℂ, z.re = 2 → ‖F z‖ ≤ C) {N : ℕ} (hn : 0 < N) :
    ((∑ n ∈ range (N+1), f n : ℤ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ordStep F N (line 2 t)) := by
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hy : 0 < (N:ℝ)+1 := by positivity
  have hi := ord_int_line hd hb hx
  have hj := ord_int_line hd hb hy
  have he' (s : ℂ) : ordStep F N s =
      (↑((N:ℝ)+1) : ℂ)*ordIntegrand F 1 ((N:ℝ)+1) s -
      (↑(N:ℝ) : ℂ)*ordIntegrand F 1 N s := by
    rw [ordStep, powerStep, cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'),
      cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one, cpow_one]
    unfold ordIntegrand
    ring
  rw [ord_exact f hn, ordSum_integral f F hf he h0 (by decide : 0 < 1) hy,
    ordSum_integral f F hf he h0 (by decide : 0 < 1) hx]
  simp_rw [he']
  rw [integral_sub (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  simp only [real_smul]
  ring

#print axioms ord_exact
#print axioms ord_integral
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory Finset

def PrefixPower (f : ℕ → ℤ) (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
    |((∑ n ∈ range (N+1), f n : ℤ) : ℝ)| ≤ K * ((N:ℝ)+1)^a

theorem ord_power (f : ℕ → ℤ) (F : ℂ → ℂ) {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1)
    (hf : ∀ n, |(f n : ℝ)| ≤ 1) (h0 : f 0 = 0)
    (he : ∀ s : ℂ, 1 < s.re → F s = ∑' n : ℕ, 1/(n:ℂ)^s * (f n : ℂ))
    {C : ℝ} (hd : ∀ z : ℂ, b < z.re → DifferentiableAt ℂ F z)
    (hc : ∀ z : ℂ, z.re = 2 → ‖F z‖ ≤ C)
    (hg : ∀ σ e : ℝ, b < σ → σ ≤ 3/2 → 0 < e →
      ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → ‖F z‖ ≤ D * stripBase z.im ^ e) :
    PrefixPower f b := by
  intro a ha
  obtain ⟨p,hbp,hp⟩ := exists_between (lt_min ha hb')
  have hpa := hp.trans_le (min_le_left _ _)
  have hpu := hp.trans_le (min_le_right _ _)
  let σ := (b+p)/2
  let e := (p-b)/4
  have hs : b < σ := by unfold σ; linarith
  have hu : σ < 1 := by unfold σ; linarith
  have hε : 0 < e := by unfold e; linarith
  have hε' : 2*e ≤ 1 := by unfold e; linarith
  obtain ⟨D,hD,hg'⟩ := hg σ e hs (by linarith) hε
  let A := ‖(1 / (2 * Real.pi) : ℝ)‖ * 3 * (smoothC 1 * D) *
    (∫ t : ℝ, stripBase t ^ (-(1+e)))
  refine ⟨|A|+1, by positivity, ?_⟩
  intro N
  rcases eq_or_ne N 0 with rfl|hne
  · simp only [Nat.cast_zero, zero_add, sum_range_one, h0, Int.cast_zero, abs_zero, Real.one_rpow]
    positivity
  have hn := Nat.pos_of_ne_zero hne
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hi := ordStep_shift (hb.trans hs.le) (by linarith) hD hε hε'
    (fun z hl _ => hd z (hs.trans_le hl)) hg' hx
  have he' := ord_integral f F hf h0 he (fun z hz => hd z (by linarith)) hc hn
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_intCast, he', norm_smul]
  calc
    _ ≤ ‖(1 / (2 * Real.pi) : ℝ)‖ *
        (3 * ((N:ℝ)+1)^(σ+2*e) * (smoothC 1 * D) * ∫ t : ℝ, stripBase t ^ (-(1+e))) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = A * ((N:ℝ)+1)^p := by rw [show σ+2*e = p by unfold σ e; ring]; unfold A; ring
    _ ≤ (|A|+1) * ((N:ℝ)+1)^p := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith) hpa.le) (by positivity)

#print axioms ord_power
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius

theorem Mright_eq {s : ℂ} (hs : 1 < s.re) : Mright s = LSeries ↗μ s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  rw [Mright, div_eq_iff (regularZeta_ne_line hs.le), regularZeta_eq (ne_zero_of_one_lt_re hs) h1]
  linear_combination -(s-1) * he

theorem mertens_power {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) (hr : RightFree b) :
    PrefixPower (fun n => μ n) b := by
  refine ord_power _ Mright hb hb' ?_ (by simp) ?_ (C := dirMajor 2)
    (fun _ h => Mright_diff (by linarith : 0 ≤ b) hr h) ?_
    (fun _ _ hl hu he => Mright_growth hb hr hl hu he)
  · intro n
    exact_mod_cast abs_moebius_le_one (n := n)
  · intro s hs
    rw [Mright_eq hs]
    have hc0 : (↗μ : ℕ → ℂ) 0 = 0 := by simp
    unfold LSeries
    refine tsum_congr fun i => ?_
    rw [LSeries.term_def₀ hc0, cpow_neg, one_div, mul_comm]
  · intro z hz
    rw [Mright_eq (by linarith : 1 < z.re)]
    apply bounded_dir_series (by norm_num) hz.ge
    intro n
    norm_cast
    exact abs_moebius_le_one

theorem Lright_small_growth {b σ ε : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ ≤ 3/2) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
      ‖Lright s‖ ≤ C * stripBase s.im ^ ε := by
  obtain ⟨C,hC,h⟩ := Mright_growth hb hr hl hu he
  have hp := dirMajor_pos (2*σ)
  refine ⟨dirMajor (2*σ)*C, by positivity, ?_⟩
  intro z h1 h2
  have hz : ‖riemannZeta (2*z)‖ ≤ dirMajor (2*σ) :=
    zeta_major (by linarith) (by rw [two_mul z, add_re]; linarith)
  rw [Lright, mul_div_assoc, norm_mul, mul_assoc]
  exact mul_le_mul hz (h z h1 h2) (norm_nonneg _) hp.le

theorem liouville_power {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) (hr : RightFree b) :
    PrefixPower (fun n => liouville n) b :=
  ord_power _ Lright hb hb' liouville_abs (by simp) (fun _ h => Lright_eq h)
    (C := dirMajor (1+1)) (fun _ h => Lright_diff hb hr h)
    (fun _ h => Lright_far_major (by norm_num : (0:ℝ) < 1) (by linarith))
    (fun _ _ hl hu he => Lright_small_growth hb hr hl hu he)

#print axioms Mright_eq
#print axioms mertens_power
#print axioms Lright_small_growth
#print axioms liouville_power
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

theorem sample_of_prefix {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => μ n) b) {a : ℝ} (ha : b < a) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k < N → |sampleM k| ≤ (N:ℝ)^a := by
  obtain ⟨p,hp,hu⟩ := exists_between ha
  obtain ⟨K,hK,hf⟩ := h p hp
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hu)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop K)] with N hN
  intro k hk
  change K ≤ (N:ℝ)^(a-p) at hN
  have hx : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N by omega)
  have hn : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hx
  refine (hf k).trans ?_
  calc
    _ ≤ (N:ℝ)^(a-p) * (N:ℝ)^p :=
      mul_le_mul hN (Real.rpow_le_rpow (by positivity) hx (by linarith)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]

theorem right_of_mertens {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => μ n) b) : RightFree b := by
  intro s hs hz
  obtain ⟨a,ha,hl⟩ := exists_between hs
  have he := (zero_forces_pile (hb.trans_lt hs) hz (hb.trans_lt ha) hl).and
    ((sample_of_prefix hb h ha).and (eventually_ge_atTop 1))
  obtain ⟨N,hN,hf,hn⟩ := he.exists
  apply hN.not_ge
  rw [pile_range hn]
  calc
    _ ≤ ∑ _k ∈ range N, (N:ℝ)^a := sum_le_sum fun k hk => hf k (mem_range.mp hk)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Real.rpow_add_one
        (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)),mul_comm]

theorem right_iff_mertens {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ PrefixPower (fun n => μ n) b :=
  ⟨mertens_power hb hb', right_of_mertens hb⟩

end ShortGate

#print axioms ShortGate.sample_of_prefix
#print axioms ShortGate.right_of_mertens
#print axioms ShortGate.right_iff_mertens
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset
open scoped ArithmeticFunction.Moebius

namespace ShortGate

theorem cross_self_le (N : ℕ) :
    (rollCross N N : ℝ) ≤ ∑ k ∈ range N, (sampleM k)^2 := by
  rw [rollCross, Int.cast_sum]
  refine sum_le_sum fun k hk => ?_
  have hn := Nat.sub_eq_zero_of_le (mem_range.mp hk).le
  have he : (∑ n ∈ band k N, μ n) = mertens k - mertens (k-N) :=
    sum_Ico_eq_sub _ (Nat.add_le_add_right (Nat.sub_le k N) 1)
  have he' : mertens 0 = 0 := by simp [mertens]
  rw [hn,he',sub_zero] at he
  have h : crossBand (band k N) ≤ (mertens k)^2 := by
    rw [← he,crossBand_sq]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  unfold sampleM
  exact_mod_cast h

theorem self_of_mertens {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => μ n) b) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (rollCross N N : ℝ) ≤ (N:ℝ)*(N:ℝ)^(2*b+e) := by
  have ha : b < b+e/2 := by linarith
  filter_upwards [sample_of_prefix hb h ha, eventually_ge_atTop 1] with N hN hn
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine (cross_self_le N).trans ?_
  calc
    _ ≤ ∑ _k ∈ range N, ((N:ℝ)^(b+e/2))^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hN k (mem_range.mp hk)) 2
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_two,← Real.rpow_add hx,
        show b+e/2+(b+e/2)=2*b+e by ring]

theorem sparseCross_of_RH (hr : RiemannHypothesis) : SparseCross := by
  intro e he L
  have hf := mertens_power le_rfl (by norm_num) (right_of_RH hr)
  obtain ⟨N,hw,hL,hn⟩ := ((self_of_mertens le_rfl hf he).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hn
  refine ⟨N,N,hL,hn,le_rfl,le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hx he.le),?_⟩
  rwa [show (2:ℝ)*(1/2) = 1 by norm_num] at hw

theorem RH_iff_sparseCross : RiemannHypothesis ↔ SparseCross :=
  ⟨sparseCross_of_RH,RH_of_sparseCross⟩

theorem W_iff_sparseCross : W ↔ SparseCross :=
  W_iff_RH.trans RH_iff_sparseCross

theorem RH_iff_mertens : RiemannHypothesis ↔ PrefixPower (fun n => μ n) (1/2) :=
  ⟨fun h => mertens_power le_rfl (by norm_num) (right_of_RH h),
    fun h => RH_of_right (right_of_mertens le_rfl h)⟩

theorem W_iff_mertens : W ↔ PrefixPower (fun n => μ n) (1/2) :=
  W_iff_RH.trans RH_iff_mertens

end ShortGate

#print axioms ShortGate.self_of_mertens
#print axioms ShortGate.RH_iff_sparseCross
#print axioms ShortGate.W_iff_sparseCross
#print axioms ShortGate.RH_iff_mertens
#print axioms ShortGate.W_iff_mertens
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

def shape (v : ℝ) := if v ≤ 1 then (1-v)^3*(5*v-1) else 0
def shapeD (v : ℝ) := if v ≤ 1 then (1-v)^2*(5*v-2) else 0

theorem shape_stop {v : ℝ} (h : 1 ≤ v) : shape v = 0 := by
  rcases h.eq_or_lt with rfl|h'
  · norm_num [shape]
  · exact if_neg (not_le.mpr h')

theorem shapeD_stop {v : ℝ} (h : 1 ≤ v) : shapeD v = 0 := by
  rcases h.eq_or_lt with rfl|h'
  · norm_num [shapeD]
  · exact if_neg (not_le.mpr h')

theorem shape_deriv (v : ℝ) : HasDerivAt shape (-4 * shapeD v) v := by
  let f := fun x : ℝ => (1-x)^3*(5*x-1)
  have hd : HasDerivAt f (-4 * ((1-v)^2*(5*v-2))) v := by
    have h := hasDerivAt_id' v
    apply ((((h.const_sub 1).pow 3).mul ((h.const_mul 5).sub_const 1))).congr_deriv
    simp only [Pi.pow_apply]
    ring
  rcases lt_trichotomy v 1 with h|h|h
  · rw [shapeD, if_pos h.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact if_pos (le_of_lt hx)
  · subst v
    rw [shapeD_stop le_rfl,mul_zero]
    have hl : HasDerivWithinAt shape 0 (Set.Iic 1) 1 := by
      have ht : HasDerivAt f 0 1 := by simpa using hd
      exact ht.hasDerivWithinAt.congr (fun y hy => if_pos (show y ≤ 1 from hy)) (if_pos le_rfl)
    have hr : HasDerivWithinAt shape 0 (Set.Ici 1) 1 :=
      (hasDerivAt_const (1:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun y hy => shape_stop hy) (shape_stop le_rfl)
    simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [shapeD_stop h.le,mul_zero]
    apply (hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    exact shape_stop (le_of_lt hx)

def shapeSum (N : ℕ) (u : ℝ) := ∑ m ∈ Icc 1 N, shape (m*u)
def shapeSlope (N : ℕ) (u : ℝ) := ∑ m ∈ Icc 1 N, m * shapeD (m*u)

theorem shape_sum_deriv (N : ℕ) (u : ℝ) :
    HasDerivAt (shapeSum N) (-4 * shapeSlope N u) u := by
  unfold shapeSum shapeSlope
  rw [mul_sum]
  refine HasDerivAt.fun_sum ?_
  intro m _
  apply ((shape_deriv (m*u)).comp u ((hasDerivAt_id' u).const_mul (m:ℝ))).congr_deriv
  ring

end ShortGate

#print axioms ShortGate.shape_deriv
#print axioms ShortGate.shape_sum_deriv
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

theorem shape_count {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : (n:ℝ) ≤ x) :
    6*x^3 * shapeSlope n (1/x) =
      n*((n:ℝ)+1) * ((n:ℝ)-1+3*(x-n)^2*(3-2*(x-n))) := by
  induction n with
  | zero => simp [shapeSlope]
  | succ n ih =>
    have h := ih ((show (n:ℝ) ≤ (↑(n+1:ℕ) : ℝ) by simp).trans hn)
    have hu : (↑(n+1:ℕ) : ℝ)*(1/x) ≤ 1 := by
      rw [← mul_div_assoc,mul_one,div_le_one hx]
      exact hn
    rw [shapeSlope, sum_Icc_succ_top (Nat.succ_pos _), mul_add, ← shapeSlope,
      h, shapeD, if_pos hu, Nat.cast_add_one]
    field_simp
    ring

theorem shape_floor {N : ℕ} {x : ℝ} (hx : 0 < x) (hu : x ≤ N) :
    shapeSlope N (1/x) = shapeSlope ⌊x⌋₊ (1/x) := by
  unfold shapeSlope
  have ht : ⌊x⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le hx.le).trans hu
  refine (sum_subset (Icc_subset_Icc le_rfl ht) ?_).symm
  intro m hm he
  have h : x < m := by
    rw [← Nat.floor_lt hx.le]
    exact lt_of_not_ge fun h => he (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,h⟩)
  rw [shapeD_stop (show 1 ≤ (m:ℝ)*(1/x) by
    rw [← mul_div_assoc,mul_one,one_le_div hx]; exact h.le),mul_zero]

theorem shape_count_real {N : ℕ} {u : ℝ} (hu : 0 < u) (hn : 1 ≤ 1/u) (hx : 1/u ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ) ≤ 1/u ∧ 1/u < n+1 ∧
      n*((n:ℝ)+1)*((n:ℝ)-1) ≤ 6*(1/u)^3 * shapeSlope N u ∧
      6*(1/u)^3 * shapeSlope N u ≤ n*((n:ℝ)+1)*((n:ℝ)+2) := by
  let x := 1/u
  have hp : 0 < x := by unfold x; positivity
  let n := ⌊x⌋₊
  have ha : (n:ℝ) ≤ x := Nat.floor_le hp.le
  have hb : x < n+1 := Nat.lt_floor_add_one _
  have hc : 1 ≤ n := (Nat.le_floor_iff hp.le).mpr (by simpa [x] using hn)
  have he : 6*x^3 * shapeSlope N u =
      n*((n:ℝ)+1) * ((n:ℝ)-1+3*(x-n)^2*(3-2*(x-n))) := by
    have h := shape_count hp ha
    rw [← shape_floor hp hx, show 1/x = u by unfold x; rw [one_div,one_div,inv_inv]] at h
    exact h
  refine ⟨n,hc,ha,hb,?_⟩
  change _ ≤ 6*x^3 * shapeSlope N u ∧ 6*x^3 * shapeSlope N u ≤ _
  rw [he]
  have ht : 0 ≤ x-n := by linarith
  have ht' : x-n ≤ 1 := by linarith
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : 0 < 3-2*(x-n) := by linarith
    exact le_add_of_nonneg_right (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_nonneg (sq_nonneg (1-(x-n))) (show 0 ≤ 1+2*(x-n) by positivity)]

end ShortGate

#print axioms ShortGate.shape_count
#print axioms ShortGate.shape_count_real
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

theorem shape_range {N : ℕ} {u : ℝ} (hu : 0 < u) (hn : 1 ≤ 1/u) (hx : 1/u ≤ N) :
    0 ≤ shapeSlope N u ∧ shapeSlope N u ≤ 1 ∧ (2 ≤ 1/u → 1/27 ≤ shapeSlope N u) := by
  obtain ⟨n,hn1,hlo,hhi,ha,hb⟩ := shape_count_real hu hn hx
  have hp : 0 < 6*(1/u)^3 := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have ht : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hm : 0 ≤ (n:ℝ)-1 := by linarith
  refine ⟨nonneg_of_mul_nonneg_right ((show 0 ≤ (n:ℝ)*(n+1)*(n-1) by positivity).trans ha) hp,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_one]
    refine hb.trans ?_
    calc
      _ ≤ 6*(n:ℝ)^3 := by
        linarith only [mul_nonneg ht.le (mul_nonneg hm (show 0 ≤ 5*(n:ℝ)+2 by positivity))]
      _ ≤ _ := by gcongr
  · intro hu'
    have hn2 : 2 ≤ n := by
      by_contra! h
      have h' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      linarith
    have hm' : 0 ≤ (n:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hn2)
    apply le_of_mul_le_mul_left _ hp
    refine le_trans ?_ ha
    calc
      _ ≤ 6*((n:ℝ)+1)^3*(1/27) := by gcongr
      _ ≤ _ := by
        have h := mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
          (mul_nonneg (show 0 ≤ 7*(n:ℝ)+1 by positivity) hm')
        linarith only [h]

def shapeW (N k : ℕ) := shapeSum N ((k:ℝ)/N) - shapeSum N ((↑(k+1:ℕ):ℝ)/N)

theorem shape_weight {N k : ℕ} (hk : 1 ≤ k) (hn : k < N) :
    0 ≤ (N:ℝ)*shapeW N k ∧ (N:ℝ)*shapeW N k ≤ 4 ∧
    (k < N/2 → 4/27 ≤ (N:ℝ)*shapeW N k) := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : (k:ℝ)/N < (↑(k+1:ℕ):ℝ)/N := by
    rw [Nat.cast_add_one]
    exact div_lt_div_of_pos_right (by linarith) hp
  have hc : Continuous (shapeSum N) := continuous_iff_continuousAt.mpr fun x =>
    (shape_sum_deriv N x).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (shapeSum N)
    (fun x => -4*shapeSlope N x) h hc.continuousOn (fun x _ => shape_sum_deriv N x)
  have hu0 : 0 < u := (show 0 < (k:ℝ)/N by positivity).trans hu.1
  have hu1 : u ≤ 1 := hu.2.le.trans ((div_le_one hp).mpr (by exact_mod_cast hn))
  have hx : 1/u ≤ N := by
    rw [div_le_iff₀ hu0, mul_comm]
    exact hl.trans ((div_le_iff₀ hp).mp hu.1.le)
  obtain ⟨ha,hb,hf⟩ := shape_range hu0 ((one_le_div hu0).mpr hu1) hx
  have he' : (N:ℝ)*shapeW N k = 4 * shapeSlope N u := by
    rw [← sub_div, Nat.cast_add_one, add_sub_cancel_left, div_div_eq_mul_div,
      div_one] at he
    unfold shapeW
    rw [Nat.cast_add_one]
    linarith
  rw [he']
  refine ⟨by positivity,by linarith,?_⟩
  intro ht
  have h2 : 2 ≤ 1/u := by
    rw [le_div_iff₀ hu0]
    have ht' : u*↑N ≤ (↑(k+1:ℕ):ℝ) := (le_div_iff₀ hp).mp hu.2.le
    have ht'' : 2*(↑(k+1:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(k+1) ≤ N by omega)
    apply le_of_mul_le_mul_right _ hp
    linarith
  linarith [hf h2]

end ShortGate

#print axioms ShortGate.shape_range
#print axioms ShortGate.shape_weight
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

theorem shape_end {N : ℕ} (hN : 1 ≤ N) : shapeSum N ((N:ℝ)/N) = 0 := by
  rw [div_self (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))]
  refine sum_eq_zero (fun m hm => shape_stop ?_)
  rw [mul_one]
  exact_mod_cast (mem_Icc.mp hm).1

theorem shape_invert {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, shapeSum N ((n:ℝ)/N)*(μ n : ℝ)) = shape (1/(N:ℝ)) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  let f := fun k : ℕ => (↑(shape ((k:ℝ)/N)) : ℂ)
  have h1 := undo (N := N) hn le_rfl f
  have hx : f 1 = (↑(shape (1/(N:ℝ))) : ℂ) := by simp [f]
  apply Complex.ofReal_injective
  rw [← hx,← h1,Complex.ofReal_sum]
  refine sum_congr rfl fun n h => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_intCast,mul_comm]
  apply congrArg (fun z : ℂ => (μ n : ℂ)*z)
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp h).1
  have hnr' := zero_lt_one.trans_le hnr
  have hm : ⌊(N:ℝ)/n⌋₊ ≤ N := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ (N:ℝ)/n by positivity)).trans
      (div_le_self hp.le hnr)
  unfold shapeSum
  rw [Complex.ofReal_sum]
  let g := fun m : ℕ => (↑(shape (m*((n:ℝ)/N))) : ℂ)
  calc
    _ = ∑ m ∈ Icc 1 ⌊(N:ℝ)/n⌋₊, g m := by
      refine (sum_subset (Icc_subset_Icc le_rfl hm) ?_).symm
      intro m hm' ho
      have hl := (mem_Icc.mp hm').1
      have hg : (N:ℝ)/n < m := by
        rw [← Nat.floor_lt (by positivity)]
        exact lt_of_not_ge fun he => ho (mem_Icc.mpr ⟨hl,he⟩)
      have ht := (div_lt_iff₀ hnr').mp hg
      have ht' : 1 ≤ m*((n:ℝ)/N) := by rw [← mul_div_assoc,one_le_div hp]; exact ht.le
      simp [shape_stop ht']
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold g f
      rw [Nat.cast_mul,mul_comm (n:ℝ),mul_div_assoc]

theorem shape_parts {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 (N-1), shapeW N n * sampleM n) = shape (1/(N:ℝ)) := by
  let g := fun n : ℕ => shapeSum N ((n:ℝ)/N)
  have ht : g N = 0 := shape_end hN
  have h := sum_Ioc_by_parts g (fun n => (μ n : ℝ)) (show 0 < N from hN)
  have h0 : (μ 0 : ℝ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,ht,zero_mul,
    sum_range_one,h0,mul_zero,sub_zero,zero_sub] at h
  rw [← shape_invert hN]
  change _ = ∑ n ∈ Icc 1 N, g n * (μ n : ℝ)
  rw [h,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← neg_mul,neg_sub]
  simp only [g,shapeW,sampleM,mertens,Int.cast_sum]

end ShortGate

#print axioms ShortGate.shape_invert
#print axioms ShortGate.shape_parts
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

def side (t : ℝ) (N : ℕ) :=
  ∑ k ∈ Icc 1 (N-1), (|sampleM k| + t*sampleM k)

theorem side_nonneg {t x : ℝ} (ht : |t| ≤ 1) : 0 ≤ |x| + t*x := by
  have h := (abs_mul t x).trans_le (mul_le_of_le_one_left (abs_nonneg x) ht)
  linarith [(abs_le.mp h).1]

theorem shape_cost {N : ℕ} (hn : 5 ≤ N) : |shape (1/(N:ℝ))| ≤ 1 := by
  have h : (5:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have ht : 5*(1/(N:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one hp]
    exact h
  have ht' : 1/(N:ℝ) ≤ 1 := by linarith
  have hu : 0 < 1/(N:ℝ) := by positivity
  rw [shape,if_pos ht',abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr ht'),
    abs_of_nonpos (sub_nonpos.mpr ht)]
  exact mul_le_one₀ (pow_le_one₀ (sub_nonneg.mpr ht') (by linarith)) (by linarith) (by linarith)

theorem shape_force {N : ℕ} (hn : 1 ≤ N) :
    (4/27) * pile (N/2) ≤
      ∑ k ∈ Icc 1 (N-1), (N:ℝ)*shapeW N k * |sampleM k| := by
  unfold pile
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ Icc 1 (N/2-1), (N:ℝ)*shapeW N k * |sampleM k| := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      have h := (shape_weight hl (show k < N by omega)).2.2 (by omega)
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega)) ?_
      intro k hk _
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      exact mul_nonneg (shape_weight hl (show k < N by omega)).1 (abs_nonneg _)

theorem shape_side {N : ℕ} (hn : 5 ≤ N) {t : ℝ} (ht : |t| ≤ 1) :
    pile (N/2) ≤ 27 * (side t N + (N:ℝ)/4) := by
  have he : (∑ k ∈ Icc 1 (N-1), (N:ℝ)*shapeW N k * (t*sampleM k)) =
      (N:ℝ)*(t*shape (1/(N:ℝ))) := by
    rw [← shape_parts (show 1 ≤ N by omega),mul_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hh : (∑ k ∈ Icc 1 (N-1), (N:ℝ)*shapeW N k * (|sampleM k|+t*sampleM k)) ≤
      4*side t N := by
    rw [side,mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mul_le_mul_of_nonneg_right (shape_weight hl (show k < N by omega)).2.1 (side_nonneg ht)
  simp only [mul_add,sum_add_distrib] at hh
  rw [he] at hh
  have hc := (abs_mul t (shape (1/(N:ℝ)))).trans_le
    (mul_le_one₀ ht (abs_nonneg _) (shape_cost hn))
  linarith only [hh,shape_force (show 1 ≤ N by omega),
    mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (Nat.cast_nonneg (α := ℝ) N)]

end ShortGate

#print axioms ShortGate.shape_cost
#print axioms ShortGate.shape_force
#print axioms ShortGate.shape_side
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

def SparseSide (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ t : ℝ, |t| ≤ 1 ∧ side t N ≤ (N:ℝ)^(a+1)

theorem side_of_mertens {b : ℝ} (hb : 1/2 ≤ b) (hf : PrefixPower (fun n => μ n) b) :
    SparseSide b := by
  intro a ha L
  obtain ⟨N,hw,hL,hN⟩ := ((sample_of_prefix hb hf ha).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨N,hL,0,by norm_num,?_⟩
  have hs : side 0 N = pile N := by simp [side,pile,sampleM]
  rw [hs,pile_range hN]
  calc
    _ ≤ ∑ _k ∈ range N, (N:ℝ)^a := sum_le_sum fun k hk => hw k (mem_range.mp hk)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Real.rpow_add_one hn.ne',mul_comm]

theorem half_absorb {a p : ℝ} (ha : 0 < a) (hp : a < p) :
    ∀ᶠ N : ℕ in atTop, 27*((N:ℝ)^(a+1)+(N:ℝ)/4) ≤ (↑(N/2:ℕ):ℝ)^(p+1) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 5,
    ht.eventually (eventually_ge_atTop (54*(3:ℝ)^(p+1)))] with N hn hw
  change 54*(3:ℝ)^(p+1) ≤ (N:ℝ)^(p-a) at hw
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 := zero_lt_one.trans_le hx
  have hu : (N:ℝ) ≤ 3 * (↑(N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  have hq : (N:ℝ) ≤ (N:ℝ)^(a+1) := by
    rw [Real.rpow_add_one hx0.ne']
    exact le_mul_of_one_le_left hx0.le (Real.one_le_rpow hx ha.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^(p+1))
  calc
    _ ≤ (3:ℝ)^(p+1) * (54*(N:ℝ)^(a+1)) := mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)
    _ = 54*(3:ℝ)^(p+1) * (N:ℝ)^(a+1) := by ring
    _ ≤ (N:ℝ)^(p-a) * (N:ℝ)^(a+1) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (N:ℝ)^(p+1) := by rw [← Real.rpow_add hx0,show p-a+(a+1)=p+1 by ring]
    _ ≤ (3 * (↑(N/2:ℕ):ℝ))^(p+1) := Real.rpow_le_rpow hx0.le hu (by linarith)
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

end ShortGate

#print axioms ShortGate.side_of_mertens
#print axioms ShortGate.half_absorb
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter
open scoped ArithmeticFunction.Moebius Topology

namespace ShortGate

theorem zero_forces_both {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0)
    {a : ℝ} (ha : 1/2 < a) (hu : a < s.re) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → (N:ℝ)^(a+1) < side t N := by
  obtain ⟨p,hp,hl⟩ := exists_between hu
  obtain ⟨L,hL⟩ := eventually_atTop.1 (zero_forces_pile hs hz (ha.trans hp) hl)
  filter_upwards [half_absorb (by linarith : 0 < a) hp, eventually_ge_atTop 5,
    eventually_ge_atTop (2*L)] with N hw hn hN
  intro t ht
  have h := hL (N/2) (by omega)
  linarith only [hw,h,shape_side hn ht]

theorem right_of_side {b : ℝ} (hb : 1/2 ≤ b) (h : SparseSide b) : RightFree b := by
  intro s hs hz
  obtain ⟨a,ha,hl⟩ := exists_between hs
  obtain ⟨L,hL⟩ := eventually_atTop.1 (zero_forces_both (hb.trans_lt hs) hz (hb.trans_lt ha) hl)
  obtain ⟨N,hN,t,ht,hf⟩ := h a ha L
  exact (hL N hN t ht).not_ge hf

theorem right_iff_side {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ SparseSide b :=
  ⟨fun h => side_of_mertens hb (mertens_power hb hb' h),right_of_side hb⟩

theorem RH_iff_side : RiemannHypothesis ↔ SparseSide (1/2) :=
  ⟨fun hr => (right_iff_side le_rfl (by norm_num)).mp (right_of_RH hr),
    fun h => RH_of_right (right_of_side le_rfl h)⟩

theorem W_iff_side : W ↔ SparseSide (1/2) := W_iff_RH.trans RH_iff_side

end ShortGate

#print axioms ShortGate.zero_forces_both
#print axioms ShortGate.right_iff_side
#print axioms ShortGate.RH_iff_side
#print axioms ShortGate.W_iff_side
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Filter

namespace FlatRate

def row (h n : ℕ) : ℝ := D h n

theorem row_add (h n H : ℕ) :
    row (h+1) (n+H) - row (h+1) n = ∑ i ∈ range H, row h (n+i+1) := by
  simp only [row, D, Int.cast_sum, Int.cast_add, sum_range_add, add_sub_cancel_left]

def leap (H : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | d+1, n => leap H f d (n+H) - leap H f d n

theorem leap_step (H h d n : ℕ) :
    leap H (row (h+1)) (d+1) n = ∑ i ∈ range H, leap H (row h) d (n+i+1) := by
  induction d generalizing n with
  | zero => simpa only [leap] using row_add h n H
  | succ d ih =>
    rw [leap,ih,ih,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show n+H+i+1 = n+i+1+H by omega,leap]

theorem leap_upper (H : ℕ) (f : ℕ → ℝ) (d n : ℕ) {A : ℝ}
    (h : ∀ m, n ≤ m → m ≤ n+d*H → |f m| ≤ A) :
    |leap H f d n| ≤ 2^d*A := by
  induction d generalizing n with
  | zero => simpa [leap] using h n le_rfl (by simp)
  | succ d ih =>
    rw [leap, pow_succ']
    simp only [Nat.succ_mul] at h
    have h1 := ih (n+H) (fun m hl hu => h m (by omega) (by omega))
    have h2 := ih n (fun m hl hu => h m hl (by omega))
    exact (abs_sub _ _).trans (by linarith only [h1,h2])

theorem row_one (n H : ℕ) : |row 1 (n+H) - row 1 n| ≤ H := by
  rw [row_add 0]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range H, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      simp only [row, D, coeff, Nat.succ_ne_zero, ↓reduceIte]
      split <;> simp
    _ = _ := by simp

theorem leap_close (H d n : ℕ) :
    |leap H (row (d+1)) d n - (H:ℝ)^d * row 1 n| ≤
      (H:ℝ)^d * ((d:ℝ)*H) := by
  induction d generalizing n with
  | zero => simp [leap]
  | succ d ih =>
    have hsum (x : ℝ) : (H:ℝ)^(d+1)*x = ∑ _i ∈ range H, (H:ℝ)^d*x := by
      rw [pow_succ',mul_assoc]
      simp
    rw [leap_step,hsum,hsum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [Nat.cast_succ]
    have hle : ((i+1:ℕ):ℝ) ≤ H := Nat.cast_le.mpr (mem_range.mp hi)
    have he := (row_one n (i+1)).trans hle
    rw [← Nat.add_assoc] at he
    have hb := mul_le_mul_of_nonneg_left he (pow_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H) d)
    have h' : |(H:ℝ)^d * row 1 (n+i+1) - (H:ℝ)^d * row 1 n| ≤ (H:ℝ)^d * H := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H) d)]
      exact hb
    have hc := ih (n+i+1)
    refine (abs_sub_le _ ((H:ℝ)^d * row 1 (n+i+1)) _).trans ?_
    linarith only [hc,h']

end FlatRate

#print axioms FlatRate.row_add
#print axioms FlatRate.leap_step
#print axioms FlatRate.leap_upper
#print axioms FlatRate.row_one
#print axioms FlatRate.leap_close
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Filter

namespace FlatRate

def cost (d : ℕ) (C : ℝ) := 2^d * C * (1+2*(d:ℝ))^(d+1) + 2*(d:ℝ)

theorem cost_pos (d : ℕ) {C : ℝ} (hp : 0 < C) : 0 < cost d C := by
  unfold cost
  positivity

theorem drop_aux (H n d : ℕ) {x C : ℝ} (hx : 0 < x) (hc : 0 ≤ C)
    (hl : x ≤ H) (hu : (H:ℝ) ≤ 2*x)
    (hb : |leap H (row (d+1)) d n| ≤ 2^d*(C*((1+2*(d:ℝ))*x)^(d+1))) :
    |row 1 n| ≤ cost d C * x := by
  have hh : (0:ℝ) < H := hx.trans_le hl
  have h := leap_close H d n
  rw [abs_sub_comm] at h
  apply le_of_mul_le_mul_left _ (pow_pos hh d)
  have hb' := abs_sub_abs_le_abs_sub ((H:ℝ)^d * row 1 n) (leap H (row (d+1)) d n)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le d)] at hb'
  have he : (2:ℝ)^d*(C*((1+2*(d:ℝ))*x)^(d+1)) ≤
       (H:ℝ)^d * (2^d * C * (1+2*(d:ℝ))^(d+1)*x) := by
    rw [mul_pow, pow_succ x]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hl d) (by positivity))
    exact le_of_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (H:ℝ)^d * d by positivity)
  unfold cost
  linarith only [h,hb,he,h2,hb']

theorem drop (d n : ℕ) {x C : ℝ} (hx : 1 ≤ x) (hn : x ≤ n) (hc : 0 ≤ C)
    (hb : ∀ m : ℕ, n ≤ m → |row (d+1) m| ≤ C*((m:ℝ)/x)^(d+1)) :
    |row 1 n| ≤ cost d C * ((n:ℝ)/x) := by
  let q := (n:ℝ)/x
  let H := ⌈q⌉₊
  have hx' := zero_lt_one.trans_le hx
  have h1 : 1 ≤ q := (one_le_div hx').mpr hn
  have hp := zero_lt_one.trans_le h1
  have hH : q ≤ H := Nat.le_ceil _
  have hH' : (H:ℝ) ≤ 2*q := by unfold H; linarith [Nat.ceil_lt_add_one hp.le]
  refine drop_aux H n d hp hc hH hH' (leap_upper H _ d n ?_)
  intro m hl hu
  have hh : (m:ℝ) ≤ n+(d:ℝ)*H := by exact_mod_cast hu
  have h2 : (H:ℝ)/x ≤ 2*q :=
    (div_le_self (Nat.cast_nonneg H) hx).trans hH'
  have h3 : (m:ℝ)/x ≤ (1+2*(d:ℝ))*q := by
    refine (div_le_div_of_nonneg_right hh hx'.le).trans ?_
    rw [add_div, mul_div_assoc]
    change q + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)]
  exact (hb m hl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) hc)

theorem base_simple (h i : ℕ) : baseRow h i ≤ ((i:ℝ)+1)^h := by
  induction h generalizing i with
  | zero => exact le_of_eq (by simp [baseRow, rows])
  | succ h ih =>
    rw [baseRow_step, pow_succ']
    have he : ((i:ℝ)+1)*((i:ℝ)+1)^h = ∑ _k ∈ range (i+1), ((i:ℝ)+1)^h := by simp
    rw [he]
    refine sum_le_sum fun k hk => (ih k).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by gcongr; exact Nat.le_of_lt_succ (mem_range.mp hk)) _

end FlatRate

#print axioms FlatRate.drop_aux
#print axioms FlatRate.drop
#print axioms FlatRate.base_simple
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex MeasureTheory

namespace FlatRate

theorem sharp_tail {c N T X : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) (hT : 0 < T) (hX : 173/T*N ≤ X)
    {s : ℂ} (ht : T ≤ |s.im|) (hs : W.edge |s.im| ≤ s.re) (hr : s.re ≤ 1) :
    ‖risIntegrand 173 N s‖ ≤ X * zoneScale W * (1+s.im^2)⁻¹ := by
  have hh := zone_ris_bound hc W hN (d := 172) (l := 0) le_rfl le_rfl hs hr
    (by norm_num) (.inl rfl)
  rw [pow_zero,one_mul,Real.rpow_one] at hh
  have h1 : T ≤ ‖s+(((172:ℕ):ℂ)+1)‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simpa only [add_im,natCast_im,one_im,add_zero] using ht
  have hk : ‖smoothK 173 s‖ ≤ (173/T) * ‖smoothK 172 s‖ := by
    rw [smoothK_step 172]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show ((172:ℕ):ℝ)+1 = 173 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hT h1
  have he : ‖risIntegrand 173 N s‖ ≤ (173/T) * ‖risIntegrand 172 N s‖ := by
    simp only [risIntegrand,norm_mul]
    calc
      _ ≤ ‖(N:ℂ)^s‖ * ((173/T * ‖smoothK 172 s‖)*‖Lright s‖) := by gcongr
      _ = _ := by ring
  refine he.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX (zoneScale_pos W).le)
    (by positivity)

theorem sharp_sum {c N T X : ℝ} (hc : 0 < c) (W : Band c)
    (hN : 1 ≤ N) (hT : 0 < T)
    (hP : N ^ W.edge T ≤ X) (hQ : 173/T * N ≤ X) :
    ‖risSum 173 N‖ ≤ zoneFactor W * X := by
  have hT' := hT.le
  have hN' := zero_lt_one.trans_le hN
  have hX : 0 ≤ X := (by positivity : 0 ≤ N ^ W.edge T).trans hP
  have hA := (W.edge_lt hc T).le
  have hC := mul_nonneg hX (zoneScale_pos W).le
  have hL : 172 ≤ 173 := by decide
  have hv (t : ℝ) (ht : |t| ≤ T) :
      ‖risIntegrand 173 N (line (W.edge T) t)‖ ≤ X * zoneScale W * (1+t^2)⁻¹ := by
    have he := line_re (W.edge T) t
    have h := zone_ris_bound hc W hN (l := 0) (d := 173) hL
      (T := T) (s := line (W.edge T) t) (by rwa [line_im]) he.ge he.le
      (by linarith) (.inl rfl)
    rw [line_im, pow_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP (zoneScale_pos W).le) (by positivity))
  have hh (z : ℂ) (hl : W.edge T ≤ z.re) (hr : z.re ≤ 1) (ht : |z.im| = T) :
      ‖risIntegrand 173 N z‖ ≤ X * zoneScale W := by
    have h := sharp_tail hc W hN hT hQ ht.ge (by rwa [ht]) hr
    exact h.trans (mul_le_of_le_one_right hC
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg z.im])))
  have ht (t : ℝ) (h : T ≤ |t|) :
      ‖risIntegrand 173 N (line 1 t)‖ ≤ X * zoneScale W * (1+t^2)⁻¹ := by
    have he := line_re 1 t
    simpa only [line_im] using sharp_tail hc W hN hT hQ (s := line 1 t)
      (by rwa [line_im]) ((W.edge_lt hc |(line 1 t).im|).le.trans he.ge) he.le
  have hb := rect_bound (by linarith [W.edge_gt T] : 0 ≤ W.edge T)
    hA hT' hC (zone_line_int hc W hN hL)
    (fun z ha _ hb => zone_ris_diff hc W hN' 173 hb ha) hv hh ht
  rw [zone_line hc W hN hL, norm_smul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  unfold zoneFactor
  ac_rfl

end FlatRate

#print axioms FlatRate.sharp_tail
#print axioms FlatRate.sharp_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Filter

namespace FlatRate

def price := (logBudget*2^171) * (174:ℝ)^2 * 173

theorem price_pos : 0 < price := by
  have h := logBudget_pos
  unfold price
  positivity

theorem loss {c x : ℝ} (hc : phaseWidth ≤ c) (W : Band c)
    (hx : 1 ≤ x) (hl : W.L ≤ x) :
    zoneOuter W * (174:ℝ)^2 * (173/x^348) ≤ price/x^174 := by
  have hp := zero_lt_one.trans_le hx
  have he : zoneOuter W ≤ (logBudget*2^171)*x^173 :=
    (le_mul_of_one_le_right (zoneOuter_pos W).le (one_le_pow₀ hx : 1 ≤ x^2)).trans
      (outer_uniform hc W hx hl)
  calc
    _ ≤ (logBudget*2^171*x^173) * 174^2 * (173/x^348) := by gcongr
    _ = price/x^175 := by
      unfold price
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left price_pos.le (by positivity)
      (pow_le_pow_right₀ hx (by norm_num : 174 ≤ 175))

theorem row_174 {c x : ℝ} (hc : phaseWidth ≤ c) (W : Band c)
    (hx : 1 ≤ x) (hl : W.L ≤ x) {m : ℕ}
    (hm : (173:ℝ)^2 ≤ m) (ht : x^348 ≤ (m:ℝ))
    (he : (m:ℝ)^(W.edge (x^348)) ≤ (173/x^348)*m) :
    |row 174 m| ≤ price*((m:ℝ)/x)^174 := by
  have hp := zero_lt_one.trans_le hx
  have hc' := phaseWidth_pos.trans_le hc
  have h0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have h1 : (1:ℝ) ≤ m := by linarith
  have hr : 1 ≤ (m:ℝ)*(173/x^348) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    linarith
  have hw := sharp_sum hc' W h1 (pow_pos hp 348) he le_rfl
  rw [mul_comm (173/x^348)] at hw
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [Nat.cast_succ] at hw hr hm ⊢
  have hh := row_via_ris (n := n) (d := 173) (by norm_num)
    (by norm_num; linarith) (zoneFactor_pos W) hr hw
  have hh' : |row 174 (n+1)| ≤
      zoneOuter W * (174:ℝ)^2 * (173/x^348) * baseRow 174 n := by
    rw [row, D_cast]
    simpa only [zoneOuter, Nat.cast_ofNat, show (173:ℝ)+1 = 174 by norm_num] using hh
  exact hh'.trans ((mul_le_mul (loss hc W hx hl) (base_simple 174 n)
    (baseRow_pos _ _).le (div_nonneg price_pos.le (by positivity))).trans_eq (by
      rw [div_pow]; ring))

theorem first_from_band {c x : ℝ} (hc : phaseWidth ≤ c) (W : Band c)
    (hx : 1 ≤ x) (hl : W.L ≤ x) {n : ℕ}
    (hn : (173:ℝ)^2 ≤ n) (ht : x^348 ≤ (n:ℝ))
    (he : 348 * Real.log x ≤ Real.log n * (width c (x^348) / 20)) :
    |(D 1 n:ℝ)| ≤ cost 173 price * ((n:ℝ)/x) := by
  have hp := zero_lt_one.trans_le hx
  have ht' : x ≤ n := (le_self_pow₀ hx (by decide : (348:ℕ) ≠ 0)).trans ht
  have h1 := hp.trans_le ht'
  refine drop 173 n hx ht' price_pos.le fun m h => ?_
  have hm : (n:ℝ) ≤ m := Nat.cast_le.mpr h
  have h0 := h1.trans_le hm
  refine row_174 hc W hx hl (hn.trans hm) (ht.trans hm) ?_
  rw [W.edge_eq (hl.trans (le_self_pow₀ hx (by decide : (348:ℕ) ≠ 0)))]
  have h' : (m:ℝ)^(leftEdge c (x^348)) ≤ (m:ℝ)/x^348 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_rpow h0,Real.log_div h0.ne' (by positivity),Real.log_pow,leftEdge]
    have hh := he.trans (mul_le_mul_of_nonneg_right (Real.log_le_log h1 hm)
      (div_nonneg (width_pos (pow_pos hp 348).le (phaseWidth_pos.trans_le hc)).le (by norm_num)))
    norm_num
    linarith only [hh]
  refine h'.trans ?_
  rw [mul_comm (173/x^348), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end FlatRate

#print axioms FlatRate.loss
#print axioms FlatRate.row_174
#print axioms FlatRate.first_from_band
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Moment

namespace FlatRate

def tax (U : ℝ) := 348 * 20 * (696*sizeConst) * (64*U) / phaseWidth

theorem tax_pos {U : ℝ} (hU : 1 ≤ U) : 0 < tax U := by
  have hp := phaseWidth_pos
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  have hu := zero_lt_one.trans_le hU
  unfold tax
  positivity

theorem size_pow {x : ℝ} (hx : 1 ≤ x) :
    logSize (x^348) ≤ 696*sizeConst*(1+Real.log x) := by
  have hs : 0 < sizeConst := by linarith [sizeConst_ge]
  refine (logSize_refine (one_le_pow₀ hx : 1 ≤ x^348)).trans ?_
  rw [Real.log_pow]
  norm_num
  linarith only [hs]

theorem enough_width {K : ℕ} {U x L : ℝ}
    (hx : 1 ≤ x) (hh : 1 ≤ Real.log x)
    (hl : 1+Real.log x ≤ 64*U*K*scale x)
    (hn : tax U * (Real.log x * scale x) ≤ L) :
    348 * Real.log x ≤ L * (width (phaseWidth*K) (x^348) / 20) := by
  have hS : 0 < sizeConst := by linarith [sizeConst_ge]
  have h1 := zero_lt_one.trans_le hh
  have hp := phaseWidth_pos
  have he : 0 < logSize (x^348) :=
    zero_lt_one.trans_le (logSize_one (by positivity))
  have hb := (size_pow hx).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  unfold tax at hn
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hn
  have ht := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) K)
  rw [width,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 20),
    le_div_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 348*Real.log x*20 by positivity),ht]

theorem band_control {U : ℝ} (hu : 1 ≤ U)
    (hw : ∀ k : ℕ, ∀ T : ℝ, startHeight U (2^k) ≤ T →
      WideAt (phaseWidth*(↑(2^k:ℕ):ℝ)) T)
    {x : ℝ} (hx : 1 ≤ x) (hl : U ≤ Real.log x) (hz : 1 ≤ Real.log (Real.log x))
    {n : ℕ} (hn : (173:ℝ)^2 ≤ n) (ht : x^348 ≤ (n:ℝ))
    (he : tax U * (Real.log x * scale x) ≤ Real.log n) :
    |(D 1 n:ℝ)| ≤ cost 173 price * ((n:ℝ)/x) := by
  obtain ⟨k,hk,hr,hs⟩ := select_scale hu hl
  let W : Band (phaseWidth*↑((2:ℕ)^k)) := ⟨startHeight U (2^k),(Real.exp_pos _).le,hw k⟩
  have hc : phaseWidth ≤ phaseWidth*↑((2:ℕ)^k) :=
    le_mul_of_one_le_right phaseWidth_pos.le (by exact_mod_cast hk)
  exact first_from_band hc W hx
    ((Real.le_log_iff_exp_le (zero_lt_one.trans_le hx)).mp hr) hn ht
    (enough_width hx (hu.trans hl) (scale_ineq hu (hu.trans hl) hz hs) he)

end FlatRate

#print axioms FlatRate.tax_pos
#print axioms FlatRate.size_pow
#print axioms FlatRate.enough_width
#print axioms FlatRate.band_control
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Moment

namespace FlatRate

def gain (L : ℝ) := (L^3 / Real.log L)^(1/5:ℝ)

theorem gain_five {L : ℝ} (hl : 1 ≤ L) (hw : 1 ≤ Real.log L) :
    gain L ^ 5 = L^3 / Real.log L := by
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hw
  rw [gain,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem gain_le {L : ℝ} (hl : 1 ≤ L) (hw : 1 ≤ Real.log L) :
    gain L ≤ L := by
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hw
  have hg : 0 ≤ gain L := by unfold gain; positivity
  apply (pow_le_pow_iff_left₀ hg hp.le (by decide : (5:ℕ) ≠ 0)).mp
  rw [gain_five hl hw]
  exact (div_le_self (by positivity) hw).trans (pow_le_pow_right₀ hl (by decide))

theorem gain_top : Tendsto gain atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5))
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with L hl hw
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hw
  apply Real.rpow_le_rpow hp.le _ (by norm_num)
  rw [le_div_iff₀ hq]
  have he : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hp]
  calc
    _ ≤ L*L := mul_le_mul_of_nonneg_left he hp.le
    _ = L^2 := (sq _).symm
    _ ≤ _ := pow_le_pow_right₀ hl (by decide)

theorem product_gain {L u : ℝ} (hl : 1 ≤ L) (hw : 1 ≤ Real.log L)
    (hu : 1 ≤ u) (he : u ≤ gain L) :
    gain L * scale (Real.exp u) ≤ L := by
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hw
  have hn := zero_lt_one.trans_le hu
  have hh := hn.trans_le he
  have hm : 0 ≤ Real.log u := Real.log_nonneg hu
  have hs : 0 ≤ scale (Real.exp u) := by unfold scale; rw [Real.log_exp]; positivity
  apply (pow_le_pow_iff_left₀ (mul_nonneg hh.le hs) hp.le (by decide : (3:ℕ) ≠ 0)).mp
  have hs' : scale (Real.exp u)^3 = u^2*Real.log u := by
    rw [scale,Real.log_exp,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [mul_pow,hs']
  calc
    _ ≤ gain L^3 * (gain L^2 * Real.log L) := by
      have h := he.trans (gain_le hl hw)
      gcongr
    _ = gain L^5 * Real.log L := by ring
    _ = L^3 := by rw [gain_five hl hw,div_mul_cancel₀ _ hq.ne']

end FlatRate

#print axioms FlatRate.gain_five
#print axioms FlatRate.gain_le
#print axioms FlatRate.gain_top
#print axioms FlatRate.product_gain
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Moment

namespace FlatRate

def slope (U : ℝ) := 1 / (348+tax U)

theorem slope_ok {U : ℝ} (hu : 1 ≤ U) :
    0 < slope U ∧ slope U ≤ 1 ∧ 348*slope U ≤ 1 ∧ tax U*slope U ≤ 1 := by
  have hp := tax_pos hu
  unfold slope
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_, ?_⟩ <;>
    rw [← mul_div_assoc,div_le_one (by positivity)] <;> linarith

theorem choose_level {U L : ℝ} (hu : 1 ≤ U) (hl : 1 ≤ L) (hw : 1 ≤ Real.log L)
    (hm : U ≤ slope U * gain L) :
    348 * (slope U * gain L) ≤ L ∧
    tax U * (slope U * gain L * scale (Real.exp (slope U * gain L))) ≤ L := by
  obtain ⟨hp,h1,h2,h3⟩ := slope_ok hu
  have hr := zero_lt_one.trans_le (hu.trans hm)
  have hg := pos_of_mul_pos_right hr hp.le
  have hb := mul_le_of_le_one_left hg.le h1
  have hs := product_gain hl hw (hu.trans hm) hb
  have hn : 0 ≤ scale (Real.exp (slope U * gain L)) := by
    rw [scale,Real.log_exp]
    have hq := Real.log_nonneg (hu.trans hm)
    positivity
  constructor
  · rw [← mul_assoc]
    exact (mul_le_of_le_one_left hg.le h2).trans (gain_le hl hw)
  · rw [mul_assoc (slope U),← mul_assoc (tax U)]
    exact (mul_le_of_le_one_left (mul_nonneg hg.le hn) h3).trans hs

theorem region :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, L ≤ Real.log n →
      |(D 1 n : ℝ)| ≤ cost 173 price * ((n:ℝ)/Real.exp (k*gain L)) := by
  obtain ⟨U,hu,hw⟩ := sharp_bands
  have hk := (slope_ok hu).1
  have hg : Tendsto (fun L => slope U * gain L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hk).mpr gain_top
  refine ⟨slope U,hk,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hg.eventually_ge_atTop U, (Real.tendsto_log_atTop.comp hg).eventually_ge_atTop 1,
    Real.tendsto_exp_atTop.eventually_ge_atTop ((173:ℝ)^2)] with L hl hq hm hz hn
  intro n h
  have h0 : (0:ℝ) < n := by
    by_contra! h'
    rw [show (n:ℝ)=0 by linarith [Nat.cast_nonneg (α := ℝ) n],Real.log_zero] at h
    linarith
  obtain ⟨h1,h2⟩ := choose_level hu hl hq hm
  have hr := zero_lt_one.trans_le (hu.trans hm)
  refine band_control hu hw (Real.one_le_exp hr.le) (by rwa [Real.log_exp])
    (by rw [Real.log_exp]; exact hz) (hn.trans ((Real.le_log_iff_exp_le h0).mp h)) ?_ ?_
  · rw [← Real.log_le_log_iff (by positivity) h0,Real.log_pow,Real.log_exp]
    norm_num
    exact h1.trans h
  · rw [Real.log_exp]
    exact h2.trans h

end FlatRate

#print axioms FlatRate.slope_ok
#print axioms FlatRate.choose_level
#print axioms FlatRate.region
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter

namespace FlatRate

theorem rate_fixed {C k : ℝ} (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, 0 ≤ X →
      C * (X/Real.exp (k*gain L)) ≤ X*Real.exp (-(k/2*gain L)) := by
  have ht : Tendsto (fun L => k/2*gain L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (half_pos hk)).mpr gain_top
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop C] with L hl
  intro X hx
  calc
    _ ≤ Real.exp (k/2*gain L) * (X/Real.exp (k*gain L)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by
      rw [div_eq_mul_inv X (Real.exp (k*gain L)),← Real.exp_neg, mul_left_comm,← Real.exp_add]
      ring_nf

theorem liouville_uniform :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, L ≤ Real.log n →
      |partialL n| ≤ (n:ℝ)*Real.exp (-(k*gain L)) := by
  obtain ⟨k,hk,h⟩ := region
  refine ⟨k/2,half_pos hk,?_⟩
  filter_upwards [h,rate_fixed (C := cost 173 price) hk] with L h1 h2
  intro n hn
  rw [partialL_D]
  exact (h1 n hn).trans (h2 _ (Nat.cast_nonneg n))

theorem liouville_first_rate :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, |(D 1 n:ℝ)| ≤
      (n:ℝ)*Real.exp (-(k*(((Real.log n)^3/Real.log (Real.log n))^(1/5:ℝ)))) := by
  obtain ⟨k,hk,h⟩ := liouville_uniform
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨k,hk,?_⟩
  filter_upwards [ht.eventually h] with n hn
  rw [← partialL_D]
  exact hn n le_rfl

end FlatRate

#print axioms FlatRate.rate_fixed
#print axioms FlatRate.liouville_uniform
#print axioms FlatRate.liouville_first_rate
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction ShortGate
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FlatRate

theorem weighted_sum (f g : ArithmeticFunction ℤ) (N : ℕ)
    {F : ℕ → ℝ} (hF : ∀ m, N < m → F m = 0) :
    (∑ k ∈ Icc 1 N, ((f*g) k : ℝ)*F k) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (f a : ℝ)*(g b : ℝ)*F (a*b) := by
  let P := (Icc 1 N) ×ˢ (Icc 1 N)
  let M := fun p : ℕ × ℕ => p.1*p.2
  let H := fun p : ℕ × ℕ => (f p.1 : ℝ)*(g p.2 : ℝ)*F (M p)
  let S := P.filter fun p => M p ≤ N
  have hs (p : ℕ × ℕ) (hp : p ∈ S) : M p ∈ Icc 1 N := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨ha,hc⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hc).1,hb⟩
  have he (k : ℕ) (hk : k ∈ Icc 1 N) :
      (S.filter fun p => M p = k) = k.divisorsAntidiagonal := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    ext p
    rw [mem_filter,Nat.mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨?_,h.1⟩⟩
    have hp : 0 < p.1*p.2 := h.1.symm ▸ (show 0 < k from h1)
    have ha : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
    have hb : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')
    have hl : p.1 ≤ k := Nat.le_of_dvd h1 ⟨p.2,h.1.symm⟩
    have hr : p.2 ≤ k := Nat.le_of_dvd h1 ⟨p.1,by rw [mul_comm,h.1]⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,hl.trans h2⟩,mem_Icc.mpr ⟨hb,hr.trans h2⟩⟩,h.1.le.trans h2⟩
  have he' : ∑ p ∈ S, H p = ∑ p ∈ P, H p := by
    refine sum_subset (filter_subset _ _) fun p hp h => ?_
    have hn : N < M p := lt_of_not_ge (fun hh => h (mem_filter.mpr ⟨hp,hh⟩))
    simp [H,hF _ hn]
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ p ∈ S with M p = k, H p := by
      refine sum_congr rfl fun k hk => ?_
      rw [he k hk,ArithmeticFunction.mul_apply, Int.cast_sum, sum_mul]
      refine sum_congr rfl fun p hp => ?_
      have hh : M p = k := (Nat.mem_divisorsAntidiagonal.mp hp).1
      simp only [H,hh,Int.cast_mul]
    _ = ∑ p ∈ S, H p := sum_fiberwise_of_maps_to hs H
    _ = ∑ p ∈ P, H p := he'
    _ = _ := by
      unfold P
      rw [sum_product]

end FlatRate

#print axioms FlatRate.weighted_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction ShortGate
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FlatRate

theorem msum (n : ℕ) : sampleM n = ∑ j ∈ Icc 1 n, (μ j : ℝ) := by
  have he : Icc 1 n = Ico 1 (n+1) := by ext i; rw [mem_Icc,mem_Ico]; omega
  rw [sampleM,mertens,Int.cast_sum,he,sum_Ico_eq_sub _ (by omega : 1 ≤ n+1),sum_range_one]
  simp

theorem inner (N a : ℕ) (ha : 1 ≤ a) :
    (∑ b ∈ Icc 1 N, (μ b : ℝ)*(if a*b ≤ N then (1:ℝ) else 0)) = sampleM (N/a) := by
  have he : (Icc 1 N).filter (fun b => a*b ≤ N) = Icc 1 (N/a) := by
    ext b
    rw [mem_filter, mem_Icc, mem_Icc, Nat.le_div_iff_mul_le ha,Nat.mul_comm b]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      have hh : b ≤ a*b := Nat.le_mul_of_pos_left b ha
      exact ⟨⟨h.1,hh.trans h.2⟩,h.2⟩
  rw [msum,← he,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  split <;> simp

theorem lambda_square (N : ℕ) :
    partialL N = ∑ k ∈ Icc 1 N, (squareCoeff k : ℝ)*sampleM (N/k) := by
  have hi : squareCoeff * μ = liouville := by
    rw [squareCoeff,mul_assoc,mul_comm (ζ : ArithmeticFunction ℤ) μ,
      moebius_mul_coe_zeta,mul_one]
  have hh := weighted_sum squareCoeff μ N
    (F := fun m => if m ≤ N then 1 else 0) (fun m hm => if_neg hm.not_ge)
  rw [hi] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · refine sum_congr rfl fun k hk => ?_
    rw [if_pos (mem_Icc.mp hk).2, mul_one]
  · refine sum_congr rfl fun k hk => ?_
    rw [← inner N k (mem_Icc.mp hk).1,mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem square_avg (N : ℕ) :
    partialL N = ∑ k ∈ Icc 1 N, sampleM (N/(k*k)) := by
  let f := fun k => sampleM (N/k)
  have h0 : f 0 = 0 := by simp [f,sample_zero]
  have hs (k : ℕ) (hk : k ∉ Icc 1 N) : f k = 0 := by
    rcases eq_or_ne k 0 with rfl|hn
    · exact h0
    have hp : N < k := by rw [mem_Icc] at hk; omega
    rw [show f k = sampleM (N/k) from rfl,Nat.div_eq_of_lt hp,sample_zero]
  have hh := squares_tsum f h0
  have hz (k : ℕ) (hk : k ∉ Icc 1 N) : f (k*k) = 0 := by
    apply hs
    intro h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have h0' : 1 ≤ k := Nat.pos_of_ne_zero (left_ne_zero_of_mul (by omega : k*k ≠ 0))
    exact hk (mem_Icc.mpr ⟨h0',(Nat.le_mul_of_pos_left k h0').trans h2⟩)
  rw [tsum_eq_sum (s := Icc 1 N) (fun k hk => by rw [hs k hk,zero_mul]),tsum_eq_sum hz] at hh
  rw [lambda_square]
  refine Eq.trans ?_ hh
  exact sum_congr rfl fun k _ => mul_comm _ _

end FlatRate

#print axioms FlatRate.msum
#print axioms FlatRate.inner
#print axioms FlatRate.lambda_square
#print axioms FlatRate.square_avg
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction ShortGate
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FlatRate

theorem square_extend {n N : ℕ} (hn : n ≤ N) :
    partialL n = ∑ k ∈ Icc 1 N, sampleM (n/(k*k)) := by
  rw [square_avg]
  refine sum_subset (Icc_subset_Icc le_rfl hn) fun k hk hh => ?_
  have hp := (mem_Icc.mp hk).1
  have h : n < k := by rw [mem_Icc] at hh; omega
  rw [Nat.div_eq_of_lt (h.trans_le (Nat.le_mul_of_pos_left k hp)),sample_zero]

theorem m_from_lambda (N : ℕ) :
    sampleM N = ∑ k ∈ Icc 1 N, (μ k : ℝ)*partialL (N/(k*k)) := by
  rcases eq_or_ne N 0 with rfl|hn
  · simp [sample_zero]
  have hs : 1 ≤ N := Nat.pos_of_ne_zero hn
  let F := fun k : ℕ => sampleM (N/(k*k))
  have hz (k : ℕ) (h : N < k) : F k = 0 := by
    unfold F
    rw [Nat.div_eq_of_lt (h.trans_le (Nat.le_mul_of_pos_left k (by omega))),sample_zero]
  have hh := weighted_sum μ (ζ : ArithmeticFunction ℤ) N hz
  rw [moebius_mul_coe_zeta] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hs⟩)]
    · simp [F]
    · intro k _ hk
      simp [ArithmeticFunction.one_apply_ne hk]
  · refine sum_congr rfl fun a _ => ?_
    rw [square_extend (Nat.div_le_self N (a*a)),mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have h : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hb).1
    rw [natCoe_apply,zeta_apply_ne h,Nat.cast_one,Int.cast_one,mul_one,
      Nat.div_div_eq_div_mul,show a*a*(b*b) = (a*b)*(a*b) by ring]

end FlatRate

#print axioms FlatRate.square_extend
#print axioms FlatRate.m_from_lambda
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset ArithmeticFunction ShortGate
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FlatRate

theorem m_restrict (N : ℕ) :
    sampleM N = ∑ k ∈ Icc 1 (Nat.sqrt N), (μ k : ℝ)*partialL (N/(k*k)) := by
  have hh : Nat.sqrt N ≤ N := by
    have h := Nat.sqrt_le' N
    nlinarith
  rw [m_from_lambda]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl hh) fun k hk hh' => ?_
  have hp := (mem_Icc.mp hk).1
  have h : Nat.sqrt N < k := by rw [mem_Icc] at hh'; omega
  rw [Nat.div_eq_of_lt (Nat.sqrt_lt.mp h),partialL_zero,mul_zero]

theorem m_shift {X Y : ℝ} (hX : 0 < X)
    (hb : ∀ n : ℕ, |partialL n| ≤ (n:ℝ)/X+Y) (N : ℕ) :
    |sampleM N| ≤ ((N:ℝ)/X)*(∑' i, sqWeight i)+(Nat.sqrt N:ℝ)*Y := by
  rw [m_restrict]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Icc 1 (Nat.sqrt N), ((N:ℝ)/X*sqWeight k+Y) := by
      refine sum_le_sum fun k hk => ?_
      have hm : |(μ k:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
      have h1 : (0:ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
      have hh : ((N/(k*k):ℕ):ℝ)*((k:ℝ)*k) ≤ N := by
        exact_mod_cast Nat.div_mul_le_self N (k*k)
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ((hb _).trans ?_)
      refine add_le_add ?_ le_rfl
      rw [sqWeight,Real.rpow_two,sq]
      calc
        _ ≤ ((N:ℝ)/(k*k))/X := div_le_div_of_nonneg_right
          ((le_div_iff₀ (by positivity)).mpr hh) hX.le
        _ = _ := by ring
    _ = (N:ℝ)/X * (∑ k ∈ Icc 1 (Nat.sqrt N), sqWeight k) + (Nat.sqrt N:ℝ)*Y := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (sqWeight_sum.sum_le_tsum _ (fun _ _ => by unfold sqWeight; positivity))
      (by positivity)) le_rfl

end FlatRate

#print axioms FlatRate.m_restrict
#print axioms FlatRate.m_shift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter Finset ShortGate

namespace FlatRate

theorem sqrt_exp {N : ℕ} {u L : ℝ} (hn : 0 < (N:ℝ)) (hu : u ≤ L)
    (hl : 4*L ≤ Real.log N) :
    (Nat.sqrt N:ℝ)*Real.exp L ≤ (N:ℝ)/Real.exp u := by
  rw [le_div_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add]
  apply (pow_le_pow_iff_left₀ (by positivity) hn.le (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.exp_nat_mul]
  have he : Real.exp ((↑(2:ℕ):ℝ)*(L+u)) ≤ N := by
    rw [← Real.le_log_iff_exp_le hn]
    norm_num
    linarith
  rw [sq (N:ℝ)]
  exact mul_le_mul (by exact_mod_cast Nat.sqrt_le' N) he (by positivity) hn.le

theorem extend_small {u L : ℝ}
    (h : ∀ n : ℕ, L ≤ Real.log n → |partialL n| ≤ (n:ℝ)*Real.exp (-u))
    (n : ℕ) : |partialL n| ≤ (n:ℝ)/Real.exp u + Real.exp L := by
  rcases le_total L (Real.log n) with h1|h1
  · rw [div_eq_mul_inv,← Real.exp_neg]
    exact (h n h1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · refine (partialL_bound n).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rcases eq_or_ne n 0 with rfl|hn
    · exact (Nat.cast_zero (R := ℝ)).le.trans (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mp h1

theorem m_uniform :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, 4*L ≤ Real.log n →
      |sampleM n| ≤ (n:ℝ)*Real.exp (-(k*gain L)) := by
  obtain ⟨p,hp,h⟩ := liouville_uniform
  let k := min p 1
  let C := (∑' i, sqWeight i)+1
  have hk : 0 < k := lt_min hp zero_lt_one
  refine ⟨k/2,half_pos hk,?_⟩
  filter_upwards [h,rate_fixed (C := C) hk,eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with L h1 h2 h3 h4
  have hl := zero_lt_one.trans_le h3
  have hw := zero_lt_one.trans_le h4
  have hg : 0 ≤ gain L := by unfold gain; positivity
  have hu : k*gain L ≤ L := (mul_le_of_le_one_left hg (min_le_right _ _)).trans (gain_le h3 h4)
  have hb (n : ℕ) (hn : L ≤ Real.log n) :
      |partialL n| ≤ (n:ℝ)*Real.exp (-(k*gain L)) := by
    refine (h1 n hn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hg)
  intro n hn
  rcases eq_or_ne n 0 with rfl|h0
  · simp [sample_zero]
  have ht : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  refine (m_shift (Real.exp_pos _) (extend_small hb) n).trans ?_
  refine (add_le_add le_rfl (sqrt_exp ht hu hn)).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) (h2 (n:ℝ) ht.le)

end FlatRate

#print axioms FlatRate.sqrt_exp
#print axioms FlatRate.extend_small
#print axioms FlatRate.m_uniform
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Filter ShortGate

namespace FlatRate

theorem gain_four {L : ℝ} (hl : 1 ≤ L) (hw : 1 ≤ Real.log L) :
    gain (4*L) ≤ 4*gain L := by
  have hp := zero_lt_one.trans_le hl
  have h1 : L ≤ 4*L := by linarith
  have h2 := Real.log_le_log hp h1
  have hq := zero_lt_one.trans_le hw
  have hh := hq.trans_le h2
  apply (pow_le_pow_iff_left₀ (by unfold gain; positivity)
    (by unfold gain; positivity) (by decide : (5:ℕ) ≠ 0)).mp
  rw [mul_pow (4:ℝ) _ 5,gain_five hl hw,gain_five (hl.trans h1) (hw.trans h2),mul_pow]
  calc
    _ ≤ 4^3 * L^3 / Real.log L :=
      div_le_div_of_nonneg_left (by positivity) hq h2
    _ = 4^3 * (L^3/Real.log L) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem m_rate :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      |sampleM n| ≤ (n:ℝ)*Real.exp (-(k*gain (Real.log n))) := by
  obtain ⟨k,hk,h⟩ := m_uniform
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => Real.log (n:ℝ)/4) atTop atTop :=
    ht.atTop_div_const (by norm_num)
  refine ⟨k/4,by positivity,?_⟩
  filter_upwards [hm.eventually h,hm.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hm).eventually_ge_atTop 1] with n hn h1 h2
  have he : 4*(Real.log n/4) = Real.log n := by ring
  have hh := gain_four h1 h2
  rw [he] at hh
  refine (hn n he.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hh hk.le]

theorem both :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, max |(D 1 n:ℝ)| |(mertens n:ℝ)| ≤
      (n:ℝ)*Real.exp (-(k*(((Real.log n)^3/Real.log (Real.log n))^(1/5:ℝ)))) := by
  obtain ⟨p,hp,h⟩ := liouville_first_rate
  obtain ⟨q,hq,g⟩ := m_rate
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨min p q,lt_min hp hq,?_⟩
  filter_upwards [h,g,ht.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n h1 h2 h3 h4
  change 1 ≤ Real.log (Real.log n) at h4
  have hg : 0 ≤ gain (Real.log n) := by unfold gain; positivity
  refine max_le (h1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)))
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hg
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hg

#check both

end FlatRate

#print axioms FlatRate.gain_four
#print axioms FlatRate.m_rate
#print axioms FlatRate.both
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def lifted {K : Type*} [RCLike K] (F : ℝ → K) (d N k : ℕ) : K :=
  if k = 0 then 0 else F ((↑(d*k : ℕ):ℝ)/N)

theorem lifted_zero {K : Type*} [RCLike K] {F : ℝ → K} (hF : ∀ {v}, 1 ≤ v → F v = 0)
    {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (k : ℕ) (hk : N < k) :
    lifted F d N k = 0 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [lifted,if_neg (by omega : k ≠ 0)]
  apply hF
  rw [one_le_div hp]
  exact_mod_cast (hk.le.trans (Nat.le_mul_of_pos_left k hd))

theorem lane_square {K : Type*} [RCLike K] (F : ℝ → K) (hF : ∀ {v}, 1 ≤ v → F v = 0)
    {d N M : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hM : N ≤ M) :
    (∑ n ∈ Icc 1 N, (∑ m ∈ Icc 1 M, F ((↑(d*m : ℕ) : ℝ)*((n:ℝ)/N))) *
        (liouville n : K)) = ∑' k, lifted F d N (k*k) := by
  let P := (Icc 1 M) ×ˢ (Icc 1 N)
  let f := lifted F d N
  let g (m n : ℕ) := f (m*n) * (liouville n : K)
  have h0 : f 0 = 0 := by simp [f,lifted]
  have hz (m n : ℕ) (hh : (m,n) ∉ P) : g m n = 0 := by
    rcases eq_or_ne m 0 with rfl|hm
    · simp [g,h0]
    rcases eq_or_ne n 0 with rfl|hn
    · simp [g,h0]
    have hu : N < m*n := by
      by_contra! h
      have h1 := (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hn)).trans (h.trans hM)
      have h2 := (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm)).trans h
      exact hh (mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,h1⟩,mem_Icc.mpr ⟨by omega,h2⟩⟩)
    unfold g
    rw [show f (m*n) = 0 from lifted_zero hF hd hN _ hu, zero_mul]
  have hs : Summable (fun p : ℕ × ℕ => f (p.1*p.2) * (liouville p.2 : K)) :=
    summable_of_ne_finset_zero (s := P) (fun p hp => hz _ _ hp)
  have ht := square_transfer f h0 hs
  rw [← hs.tsum_prod,tsum_eq_sum (s := P) (fun p hp => hz _ _ hp),sum_product] at ht
  refine Eq.trans ?_ ht
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have hp := Nat.mul_pos (mem_Icc.mp hm).1 (mem_Icc.mp hn).1
  change _ = f (m*n) * (liouville n : K)
  unfold f
  rw [lifted,if_neg hp.ne']
  congr 2
  push_cast
  ring

theorem partialL_range (n : ℕ) :
    partialL n = (↑(∑ i ∈ range (n+1), liouville i : ℤ) : ℝ) := by
  have he : Icc 1 n = Ico 1 (n+1) := by ext i; rw [mem_Icc,mem_Ico]; omega
  rw [partialL,Int.cast_sum,he,sum_Ico_eq_sub _ (by omega : 1 ≤ n+1),sum_range_one]
  simp

end RawGate

#print axioms RawGate.lifted_zero
#print axioms RawGate.lane_square
#print axioms RawGate.partialL_range
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def edge (s : ℂ) (v : ℝ) :=
  if v ≤ 1 then 1 + (s*v-1-s)*(v:ℂ)^s else 0

theorem edge_eq (s : ℂ) {v : ℝ} (hv : 0 < v) :
    pulse s v * (v:ℂ)^s = edge s v := by
  have hn : (v:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hv.ne'))
  by_cases h : v ≤ 1
  · rw [pulse,edge,if_pos h,if_pos h,cpow_neg]
    field_simp
    ring
  · simp [pulse,edge,h]

theorem edge_bound {s : ℂ} (hs : 0 < s.re) {v : ℝ} (hv : 0 ≤ v) :
    ‖edge s v‖ ≤ 2+2*‖s‖ := by
  rcases hv.eq_or_lt with h|h
  · rw [← h]
    simp only [edge,if_pos zero_le_one,ofReal_zero,zero_cpow (ne_zero_of_re_pos hs),
      mul_zero,add_zero,norm_one]
    linarith [norm_nonneg s]
  by_cases hh : v ≤ 1
  · rw [edge,if_pos hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,norm_cpow_eq_rpow_re_of_pos h]
    have he : v^s.re ≤ 1 := Real.rpow_le_one hv hh hs.le
    have h1 := norm_sub_le (s*(v:ℂ)) 1
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hv,norm_one] at h1
    have h2 := norm_sub_le (s*(v:ℂ)-1) s
    linarith only [h1,h2,mul_le_of_le_one_right (norm_nonneg s) hh,
      mul_le_of_le_one_right (norm_nonneg (s*(v:ℂ)-1-s)) he]
  · rw [edge,if_neg hh,norm_zero]
    positivity

theorem edge_limit {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    Tendsto (fun N : ℕ => edge s (x/N)) atTop (𝓝 1) := by
  let g (v : ℝ) := 1+(s*v-1-s)*(v:ℂ)^s
  have hc : Continuous g :=
    continuous_const.add (((continuous_const.mul continuous_ofReal).sub continuous_const).sub
      continuous_const |>.mul (continuous_ofReal_cpow_const hs))
  have h0 : g 0 = 1 := by simp [g,zero_cpow (ne_zero_of_re_pos hs)]
  have ht := tendsto_const_div_atTop_nhds_zero_nat x
  have h := (hc.tendsto 0).comp ht
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N hN
  exact (if_pos (show x/N ≤ 1 from hN.le)).symm

theorem edge_lift {s : ℂ} (hs : 0 < s.re) {d N : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ N) (k : ℕ) :
    lifted (pulse s) d N (k*k) / (N:ℂ)^s =
      (d:ℂ)^(-s) * (1/(k:ℂ)^(2*s) * edge s ((↑(d*(k*k):ℕ):ℝ)/N)) := by
  rcases eq_or_ne k 0 with rfl|hk
  · have h2 : 2*s ≠ 0 := mul_ne_zero (by norm_num) (ne_zero_of_re_pos hs)
    simp [lifted,zero_cpow h2]
  let u := d*(k*k)
  have hu : 0 < u := Nat.mul_pos hd (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk))
  have hr : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have ht : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hu.ne'))
  rw [lifted,if_neg (mul_ne_zero hk hk)]
  calc
    _ = edge s ((u:ℝ)/N)/(u:ℂ)^s := by
      rw [← edge_eq s (div_pos hr hp),ofReal_div,div_cpow_ofReal_nonneg hr.le hp.le,
        ofReal_natCast,ofReal_natCast]
      change pulse s ((u:ℝ)/N)/(N:ℂ)^s = _
      field_simp
    _ = _ := by
      unfold u
      rw [Nat.cast_mul (α := ℂ) d (k*k),natCast_mul_natCast_cpow d (k*k),
        Nat.cast_mul (α := ℂ) k k,natCast_mul_natCast_cpow k k,
        two_mul,cpow_add _ _ (Nat.cast_ne_zero.mpr hk),cpow_neg]
      simp only [div_eq_mul_inv,mul_inv]
      ring

end RawGate

#print axioms RawGate.edge_eq
#print axioms RawGate.edge_bound
#print axioms RawGate.edge_limit
#print axioms RawGate.edge_lift
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def traceSq (s : ℂ) (d N : ℕ) := ∑' k, lifted (pulse s) d N (k*k)

theorem trace_limit {s : ℂ} (hs : 1/2 < s.re) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => traceSq s d N / (N:ℂ)^s) atTop
      (𝓝 ((d:ℂ)^(-s) * riemannZeta (2*s))) := by
  have h0 : 0 < s.re := by linarith
  have h2 : 1 < (2*s).re := by rw [two_mul,add_re]; linarith
  let g (k : ℕ) := 1/(k:ℂ)^(2*s)
  let f (N k : ℕ) := g k * edge s ((↑(d*(k*k):ℕ):ℝ)/N)
  have hg : Summable g := Complex.summable_one_div_nat_cpow.mpr h2
  have hu (k : ℕ) : Tendsto (fun N => f N k) atTop (𝓝 (g k)) := by
    simpa only [mul_one] using (edge_limit h0 (↑(d*(k*k):ℕ):ℝ)).const_mul (g k)
  have hh : ∀ᶠ N : ℕ in atTop, ∀ k, ‖f N k‖ ≤ ‖g k‖*(2+2*‖s‖) := by
    filter_upwards with N
    intro k
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (edge_bound h0 (by positivity)) (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence (hg.norm.mul_right (2+2*‖s‖)) hu hh
  rw [zeta_eq_tsum_one_div_nat_cpow h2]
  refine (ht.const_mul ((d:ℂ)^(-s))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  change (d:ℂ)^(-s) * (∑' k, f N k) = traceSq s d N / (N:ℂ)^s
  rw [traceSq,← tsum_mul_left,← tsum_div_const]
  exact tsum_congr fun k => (edge_lift h0 hd hN k).symm

def scanL (s : ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, scan s N n * (liouville n : ℂ)

theorem scanL_eq (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    scanL s N = traceSq s 1 N - 3*traceSq s 2 N + 2*traceSq s 4 N := by
  have hp : ∀ {v}, 1 ≤ v → pulse s v = 0 := fun {_} => pulse_stop s
  unfold scanL traceSq
  rw [← lane_square (pulse s) hp (by decide : 1 ≤ 1) hN (by omega : N ≤ 4*N),
      ← lane_square (pulse s) hp (by decide : 1 ≤ 2) hN (by omega : N ≤ 2*N),
      ← lane_square (pulse s) hp (by decide : 1 ≤ 4) hN le_rfl,
      mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [scan_channels]
  unfold channel
  ring

theorem scanL_limit {s : ℂ} (hs : 1/2 < s.re) :
    Tendsto (fun N : ℕ => scanL s N / (N:ℂ)^s) atTop
      (𝓝 (pulseZ s * riemannZeta (2*s))) := by
  have ht := ((trace_limit hs (by decide : 1 ≤ 1)).sub
    ((trace_limit hs (by decide : 1 ≤ 2)).const_mul (3:ℂ))).add
      ((trace_limit hs (by decide : 1 ≤ 4)).const_mul (2:ℂ))
  have h4 : (4:ℂ)^(-s) = (2:ℂ)^(-s)*(2:ℂ)^(-s) := by
    have he := natCast_mul_natCast_cpow 2 2 (-s)
    norm_num at he
    exact he
  simp only [Nat.cast_one,Nat.cast_ofNat,one_cpow,h4,one_mul] at ht
  have he : pulseZ s * riemannZeta (2*s) =
      riemannZeta (2*s)-3*(2^(-s)*riemannZeta (2*s))+
        2*(2^(-s)*2^(-s)*riemannZeta (2*s)) := by
    unfold pulseZ
    ring
  rw [he]
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [scanL_eq s hN]
  ring

end RawGate

#print axioms RawGate.trace_limit
#print axioms RawGate.scanL_eq
#print axioms RawGate.scanL_limit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def mass (N : ℕ) := ∑ n ∈ Icc 1 (N-1), |partialL n|

theorem scanL_parts (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    scanL s N = -∑ n ∈ Icc 1 (N-1),
      (scan s N (n+1)-scan s N n) * (partialL n : ℂ) := by
  have h := sum_Ioc_by_parts (scan s N) (fun n => (liouville n : ℂ)) (show 0 < N from hN)
  have h0 : (liouville 0 : ℂ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,
    scan_stop s hN,zero_mul,sum_range_one,h0,mul_zero,sub_zero,zero_sub] at h
  simpa only [scanL,partialL_range,ofReal_sum,ofReal_intCast,Int.cast_sum] using h

theorem scanL_le {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1) (hz : riemannZeta s = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖scanL s N‖ ≤ (‖s‖*pulseCost s / N)*mass N := by
  rw [scanL_parts s hN,norm_neg,mass,mul_sum]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun n hn => ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (scan_step hs hu hz hN (mem_Icc.mp hn).1) (abs_nonneg _)

theorem root_mass {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*(N:ℝ)^(s.re+1) ≤ mass N := by
  have hu : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have h2 : 1 < (2*s).re := by rw [two_mul,add_re]; linarith
  let r := ‖pulseZ s * riemannZeta (2*s)‖
  have hr : 0 < r := norm_pos_iff.mpr
    (mul_ne_zero (pulseZ_ne hs.le hu) (riemannZeta_ne_zero_of_one_le_re h2.le))
  have hc := pulseCost_pos s
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by linarith))
  have ht := (scanL_limit hs).norm.eventually (lt_mem_nhds (half_lt_self hr))
  refine ⟨(r/2)/(‖s‖*pulseCost s),by positivity,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with N hN hn
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  change r/2 < ‖scanL s N / (N:ℂ)^s‖ at hN
  rw [norm_div,norm_natCast_cpow_of_pos hn,lt_div_iff₀ (by positivity)] at hN
  have he := hN.le.trans (scanL_le hs.le hu hz hn)
  rw [Real.rpow_add_one hp.ne']
  calc
    _ = (r/2*(N:ℝ)^s.re) * ((N:ℝ)/(‖s‖*pulseCost s)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he
      (show 0 ≤ (N:ℝ)/(‖s‖*pulseCost s) by positivity)).trans_eq (by field_simp)

end RawGate

#print axioms RawGate.scanL_parts
#print axioms RawGate.scanL_le
#print axioms RawGate.root_mass
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def bias (N : ℕ) := ∑' k, lifted shape 1 N (k*k)

theorem bias_parts {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 (N-1), shapeW N n * partialL n) = bias N := by
  let g := fun n : ℕ => shapeSum N ((n:ℝ)/N)
  have ht : g N = 0 := shape_end hN
  have h := sum_Ioc_by_parts g (fun n => (liouville n : ℝ)) (show 0 < N from hN)
  have h0 : (liouville 0 : ℝ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,ht,zero_mul,
    sum_range_one,h0,mul_zero,sub_zero,zero_sub] at h
  have he : (∑ n ∈ Icc 1 N, g n * (liouville n : ℝ)) = bias N := by
    simpa only [g,bias,shapeSum,one_mul] using
      (lane_square shape shape_stop (by decide : 1 ≤ 1) hN le_rfl)
  rw [← he,h,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← neg_mul,neg_sub]
  simp only [g,shapeW,partialL_range,Int.cast_sum]

theorem bias_le {N : ℕ} (hN : 1 ≤ N) : |bias N| ≤ 4*Real.sqrt N := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hu (k : ℕ) (hk : k ∉ Icc 1 (Nat.sqrt N)) : lifted shape 1 N (k*k) = 0 := by
    rcases eq_or_ne k 0 with rfl|hn
    · simp [lifted]
    have h : Nat.sqrt N < k := by rw [mem_Icc] at hk; omega
    exact lifted_zero shape_stop (by decide : 1 ≤ 1) hN _ (Nat.sqrt_lt.mp h)
  rw [bias,tsum_eq_sum hu]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Icc 1 (Nat.sqrt N), (4:ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have h0 : k*k ≠ 0 := (Nat.mul_pos (mem_Icc.mp hk).1 (mem_Icc.mp hk).1).ne'
      rw [lifted,if_neg h0,one_mul]
      let x := (↑(k*k:ℕ):ℝ)/N
      have hx : 0 ≤ x := by unfold x; positivity
      change |shape x| ≤ 4
      by_cases h : x ≤ 1
      · rw [shape,if_pos h,abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr h)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ (sub_nonneg.mpr h) (by linarith))).trans
            (abs_le.mpr ⟨by linarith,by linarith⟩)
      · simp [shape,h]
    _ = 4*(Nat.sqrt N:ℝ) := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Real.le_sqrt (by positivity) hp.le).mpr (by exact_mod_cast Nat.sqrt_le' N)

end RawGate

#print axioms RawGate.bias_parts
#print axioms RawGate.bias_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def budget (t : ℝ) (N : ℕ) :=
  ∑ n ∈ Icc 1 (N-1), (|partialL n|+t*partialL n)

theorem bias_force {N : ℕ} (hn : 1 ≤ N) :
    (4/27)*mass (N/2) ≤ ∑ k ∈ Icc 1 (N-1), (N:ℝ)*shapeW N k * |partialL k| := by
  unfold mass
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ Icc 1 (N/2-1), (N:ℝ)*shapeW N k * |partialL k| := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      have h := (shape_weight hl (show k < N by omega)).2.2 (by omega)
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega)) ?_
      intro k hk _
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      exact mul_nonneg (shape_weight hl (show k < N by omega)).1 (abs_nonneg _)

theorem bias_budget {N : ℕ} (hn : 1 ≤ N) {t : ℝ} (ht : |t| ≤ 1) :
    mass (N/2) ≤ 27 * (budget t N + (N:ℝ)*Real.sqrt N) := by
  have he : (∑ k ∈ Icc 1 (N-1), (N:ℝ)*shapeW N k * (t*partialL k)) =
      (N:ℝ)*(t*bias N) := by
    rw [← bias_parts hn,mul_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hh : (∑ k ∈ Icc 1 (N-1), (N:ℝ)*shapeW N k * (|partialL k|+t*partialL k)) ≤
      4*budget t N := by
    rw [budget,mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mul_le_mul_of_nonneg_right (shape_weight hl (show k < N by omega)).2.1 (side_nonneg ht)
  simp only [mul_add,sum_add_distrib] at hh
  rw [he] at hh
  have hc := (abs_mul t (bias N)).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (bias_le hn))
  linarith only [hh,bias_force hn,
    mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (Nat.cast_nonneg (α := ℝ) N)]

theorem budget_absorb {a p c : ℝ} (ha : 1/2 < a) (hp : a < p) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 27*((N:ℝ)^(a+1)+(N:ℝ)*Real.sqrt N) <
      c * (↑(N/2:ℕ):ℝ)^(p+1) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 5,
    ht.eventually (eventually_gt_atTop (54*(3:ℝ)^(p+1)/c))] with N hn hw
  change 54*(3:ℝ)^(p+1)/c < (N:ℝ)^(p-a) at hw
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 := zero_lt_one.trans_le hx
  have hu : (N:ℝ) ≤ 3 * (↑(N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  have hq : (N:ℝ)*Real.sqrt N ≤ (N:ℝ)^(a+1) := by
    rw [Real.rpow_add_one hx0.ne',Real.sqrt_eq_rpow,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx ha.le) hx0.le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (3:ℝ)^(p+1) by positivity)
  calc
    _ ≤ (3:ℝ)^(p+1) * (54*(N:ℝ)^(a+1)) := mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)
    _ = 54*(3:ℝ)^(p+1) * (N:ℝ)^(a+1) := by ring
    _ < ((N:ℝ)^(p-a)*c) * (N:ℝ)^(a+1) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hw) (by positivity)
    _ = c*(N:ℝ)^(p+1) := by
      rw [mul_comm _ c,mul_assoc,← Real.rpow_add hx0,show p-a+(a+1)=p+1 by ring]
    _ ≤ c * (3 * (↑(N/2:ℕ):ℝ))^(p+1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx0.le hu (by linarith)) hc.le
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)];ring

end RawGate

#print axioms RawGate.bias_force
#print axioms RawGate.bias_budget
#print axioms RawGate.budget_absorb
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def SparseL (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ t : ℝ, |t| ≤ 1 ∧ budget t N ≤ (N:ℝ)^(a+1)

theorem root_both {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0)
    {a : ℝ} (ha : 1/2 < a) (hu : a < s.re) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → (N:ℝ)^(a+1) < budget t N := by
  obtain ⟨c,hc,h⟩ := root_mass hs hz
  obtain ⟨L,hL⟩ := eventually_atTop.1 h
  filter_upwards [budget_absorb ha hu hc,eventually_ge_atTop 1,
    eventually_ge_atTop (2*L)] with N hw hn hN
  intro t ht
  linarith only [hw,hL (N/2) (by omega),bias_budget hn ht]

theorem right_of_sparseL {b : ℝ} (hb : 1/2 ≤ b) (h : SparseL b) : RightFree b := by
  intro s hs hz
  obtain ⟨a,ha,hl⟩ := exists_between hs
  obtain ⟨L,hL⟩ := eventually_atTop.1 (root_both (hb.trans_lt hs) hz (hb.trans_lt ha) hl)
  obtain ⟨N,hN,t,ht,hf⟩ := h a ha L
  exact (hL N hN t ht).not_ge hf

theorem sparseL_of_prefix {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => liouville n) b) : SparseL b := by
  intro a ha L
  obtain ⟨p,hp,hu⟩ := exists_between ha
  obtain ⟨K,hK,hf⟩ := h p hp
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hu)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,hL,hn⟩ := ((ht.eventually (eventually_ge_atTop K)).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  change K ≤ (N:ℝ)^(a-p) at hN
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hL,0,by norm_num,?_⟩
  unfold budget
  simp only [zero_mul,add_zero]
  calc
    _ ≤ ∑ _k ∈ Icc 1 (N-1), (N:ℝ)^a := by
      refine sum_le_sum fun k hk => ?_
      have hh := (mem_Icc.mp hk).2
      have hr : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N by omega)
      rw [partialL_range]
      refine (hf k).trans ?_
      calc
        _ ≤ (N:ℝ)^(a-p) * (N:ℝ)^p :=
          mul_le_mul hN (Real.rpow_le_rpow (by positivity) hr (by linarith))
            (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Real.rpow_add_one hx.ne',mul_comm _ (N:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega)) (by positivity)

theorem right_iff_sparseL {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ SparseL b :=
  ⟨fun h => sparseL_of_prefix hb (liouville_power hb hb' h),right_of_sparseL hb⟩

theorem RH_iff_sparseL : RiemannHypothesis ↔ SparseL (1/2) :=
  ⟨fun h => (right_iff_sparseL le_rfl (by norm_num)).mp (right_of_RH h),
    fun h => RH_of_right (right_of_sparseL le_rfl h)⟩

theorem W_iff_sparseL : W ↔ SparseL (1/2) := W_iff_RH.trans RH_iff_sparseL

theorem W_iff_liouville : W ↔ PrefixPower (fun n => liouville n) (1/2) :=
  ⟨fun hw => liouville_power le_rfl (by norm_num) (right_of_RH (RH_of_W hw)),
    fun h => W_iff_sparseL.mpr (sparseL_of_prefix le_rfl h)⟩

#check SparseL
#check W_iff_sparseL
#check W_iff_liouville

end RawGate

#print axioms RawGate.root_both
#print axioms RawGate.right_of_sparseL
#print axioms RawGate.sparseL_of_prefix
#print axioms RawGate.right_iff_sparseL
#print axioms RawGate.RH_iff_sparseL
#print axioms RawGate.W_iff_sparseL
#print axioms RawGate.W_iff_liouville
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

def energy (t : ℝ) (N : ℕ) :=
  ∑ n ∈ Icc 1 (N-1), (|partialL n| + t * partialL n)^2 / ((n:ℝ)*(n+1))

def SparseEnergy (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ t : ℝ, |t| ≤ 1 ∧ energy t N ≤ (N:ℝ)^(2*a-1)

def SparseSquare (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ energy 0 N ≤ (N:ℝ)^(2*a-1)

theorem energy_cs (N : ℕ) (t : ℝ) :
    (budget t N)^2 ≤ (N:ℝ)^3 * energy t N := by
  let g (n : ℕ) := |partialL n| + t * partialL n
  let S := Icc 1 (N-1)
  have hh : (budget t N)^2 ≤ (S.card:ℝ) * ∑ n ∈ S, (g n)^2 := by
    simpa [S,g,budget] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
  refine hh.trans ?_
  have hc : (S.card:ℝ) ≤ N := Nat.cast_le.mpr (by rw [show S = Icc 1 (N-1) from rfl,Nat.card_Icc];omega)
  rw [show (N:ℝ)^3 = (N:ℝ)*N^2 by ring,mul_assoc]
  refine mul_le_mul hc ?_ (by positivity) (by positivity)
  rw [energy,mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have h1 : 0 < (n:ℝ) := Nat.cast_pos.mpr hl
  have h2 : (n:ℝ)+1 ≤ N := by exact_mod_cast (by omega : n+1 ≤ N)
  have h3 : (n:ℝ)*(n+1) ≤ (N:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  change (g n)^2 ≤ (N:ℝ)^2 * ((g n)^2 / ((n:ℝ)*(n+1)))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ ((g n)^2)]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

theorem root_energy {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0)
    {a : ℝ} (ha : 1/2 < a) (hu : a < s.re) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → (N:ℝ)^(2*a-1) < energy t N := by
  filter_upwards [root_both hs hz ha hu,eventually_ge_atTop 1] with N hN hn
  intro t ht
  have hx : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hq := hN t ht
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hx.le 3)
  calc
    _ = ((N:ℝ)^(a+1))^2 := by
      rw [← Real.rpow_natCast _ 3, pow_two,← Real.rpow_add hx,← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    _ < (budget t N)^2 := by
      exact pow_lt_pow_left₀ hq (by positivity) (by decide : (2:ℕ) ≠ 0)
    _ ≤ _ := energy_cs N t

theorem right_of_energy {b : ℝ} (hb : 1/2 ≤ b) (h : SparseEnergy b) : RightFree b := by
  intro s hs hz
  obtain ⟨a,ha,hl⟩ := exists_between hs
  obtain ⟨L,hL⟩ := eventually_atTop.1 (root_energy (hb.trans_lt hs) hz (hb.trans_lt ha) hl)
  obtain ⟨N,hN,t,ht,hf⟩ := h a ha L
  exact (hL N hN t ht).not_ge hf

end RawGate

#print axioms RawGate.energy_cs
#print axioms RawGate.root_energy
#print axioms RawGate.right_of_energy
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

theorem square_major {n N : ℕ} (hn : 1 ≤ n) (hu : n ≤ N) {p q K : ℝ}
    (hk : 0 < K) (hp : 1/2 < p) (hq : p < q)
    (hf : |partialL n| ≤ K*((n:ℝ)+1)^p) :
    |partialL n|^2 / ((n:ℝ)*(n+1)) ≤
      (K*(2:ℝ)^p)^2 * (N:ℝ)^(2*q-1) * (1/(n:ℝ)^(1+2*(q-p))) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx := zero_lt_one.trans_le h1
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hu
  have he : |partialL n| ≤ K*(2:ℝ)^p*(n:ℝ)^p := by
    rw [mul_assoc,← Real.mul_rpow (by norm_num) hx.le]
    exact hf.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hk.le)
  calc
    _ ≤ (K*(2:ℝ)^p*(n:ℝ)^p)^2 / (n:ℝ)^2 := by
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) he 2)
        (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hx.le)
    _ = (K*(2:ℝ)^p)^2 * (n:ℝ)^(2*q-1) * (1/(n:ℝ)^(1+2*(q-p))) := by
      rw [mul_pow, mul_div_assoc, mul_assoc]
      apply congrArg (fun x : ℝ => (K*(2:ℝ)^p)^2 * x)
      rw [pow_two,← Real.rpow_add hx,← Real.rpow_two,← Real.rpow_sub hx,
        ← mul_div_assoc,mul_one,← Real.rpow_sub hx]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le hn' (by linarith)) (sq_nonneg _)) (by positivity)

theorem energy_of_prefix {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => liouville n) b) {a : ℝ} (ha : b < a) :
    ∀ᶠ N : ℕ in atTop, energy 0 N ≤ (N:ℝ)^(2*a-1) := by
  obtain ⟨q,hq,haq⟩ := exists_between ha
  obtain ⟨p,hp,hpq⟩ := exists_between hq
  obtain ⟨K,hK,hf⟩ := h p hp
  let f (k : ℕ) := 1/(k:ℝ)^(1+2*(q-p))
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  let C := (K*(2:ℝ)^p)^2
  have hc : 0 ≤ C := sq_nonneg _
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 2*(a-q))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (C * ∑' k, f k)),
    eventually_ge_atTop 1] with N hN hn
  change C * (∑' k, f k) ≤ (N:ℝ)^(2*(a-q)) at hN
  have h0 : (0:ℝ) < N := Nat.cast_pos.mpr hn
  simp only [energy,zero_mul,add_zero]
  calc
    _ ≤ ∑ k ∈ Icc 1 (N-1), C * (N:ℝ)^(2*q-1)*f k := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      exact square_major hl (show k ≤ N by omega) hK (hb.trans_lt hp) hpq
        (by rw [partialL_range]; exact hf k)
    _ ≤ C * (N:ℝ)^(2*q-1) * (∑' k, f k) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun k _ => by unfold f; positivity)) (by positivity)
    _ = C * (∑' k, f k) * (N:ℝ)^(2*q-1) := by ring
    _ ≤ (N:ℝ)^(2*(a-q)) * (N:ℝ)^(2*q-1) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [← Real.rpow_add h0,show 2*(a-q)+(2*q-1)=2*a-1 by ring]

end RawGate

#print axioms RawGate.square_major
#print axioms RawGate.energy_of_prefix
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Finset ArithmeticFunction ShortGate
open scoped Topology

namespace RawGate

theorem energy_of_square {b : ℝ} (h : SparseSquare b) : SparseEnergy b := by
  intro a ha L
  obtain ⟨N,hn,he⟩ := h a ha L
  exact ⟨N,hn,0,by norm_num,he⟩

theorem square_of_right {b : ℝ} (hb : 1/2 ≤ b) (h1 : b < 1) (h : RightFree b) :
    SparseSquare b := by
  intro a ha L
  exact ((eventually_ge_atTop L).and
    (energy_of_prefix hb (liouville_power hb h1 h) ha)).exists

theorem right_iff_energy {b : ℝ} (hb : 1/2 ≤ b) (h1 : b < 1) :
    RightFree b ↔ SparseEnergy b :=
  ⟨fun h => energy_of_square (square_of_right hb h1 h),right_of_energy hb⟩

theorem right_iff_square {b : ℝ} (hb : 1/2 ≤ b) (h1 : b < 1) :
    RightFree b ↔ SparseSquare b :=
  ⟨square_of_right hb h1,fun h => right_of_energy hb (energy_of_square h)⟩

theorem RH_iff_energy : RiemannHypothesis ↔ SparseEnergy (1/2) :=
  ⟨fun h => (right_iff_energy le_rfl (by norm_num)).mp (right_of_RH h),
    fun h => RH_of_right (right_of_energy le_rfl h)⟩

theorem RH_iff_square : RiemannHypothesis ↔ SparseSquare (1/2) :=
  ⟨fun h => (right_iff_square le_rfl (by norm_num)).mp (right_of_RH h),
    fun h => RH_of_right (right_of_energy le_rfl (energy_of_square h))⟩

theorem W_iff_energy : W ↔ SparseEnergy (1/2) := W_iff_RH.trans RH_iff_energy

theorem W_iff_square : W ↔ SparseSquare (1/2) := W_iff_RH.trans RH_iff_square

#check energy
#check SparseEnergy
#check SparseSquare
#check RH_iff_energy
#check W_iff_square

end RawGate

#print axioms RawGate.energy_of_square
#print axioms RawGate.square_of_right
#print axioms RawGate.right_iff_energy
#print axioms RawGate.right_iff_square
#print axioms RawGate.RH_iff_energy
#print axioms RawGate.RH_iff_square
#print axioms RawGate.W_iff_energy
#print axioms RawGate.W_iff_square
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

def addPair (n : ℕ) : ℝ := ∑ k ∈ range (n+1), partialL k * partialL (n-k)

def PairBound (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
    addPair n ≤ (K * (n:ℝ)^a)^2 * ((n:ℝ)+1)

def scale (t : ℝ) := (1 - exp (-t))⁻¹

theorem heat_total {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, heat n t) = scale t := by
  simp only [heat_pow, scale]
  exact tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))

theorem scale_pos {t : ℝ} (ht : 0 < t) : 0 < scale t :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht)))

theorem heat_cauchy {f g : ℕ → ℝ} {t : ℝ}
    (hf : Summable (fun n => f n * heat n t))
    (hg : Summable (fun n => g n * heat n t)) :
    HasSum (fun n => (∑ k ∈ range (n+1), f k * g (n-k)) * heat n t)
      ((∑' k, f k * heat k t) * ∑' k, g k * heat k t) := by
  have h := hasSum_sum_range_mul_of_summable_norm hf.norm hg.norm
  suffices he : (fun n => (∑ k ∈ range (n+1), f k * g (n-k)) * heat n t) =
      (fun n => ∑ k ∈ range (n+1), (f k * heat k t) * (g (n-k) * heat (n-k) t)) by
    rw [he]
    exact h
  funext n
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hh : heat k t * heat (n-k) t = heat n t := by
    rw [heat_pow,heat_pow,heat_pow,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [← hh]
  ring

end PairGate

#print axioms PairGate.heat_total
#print axioms PairGate.scale_pos
#print axioms PairGate.heat_cauchy
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

theorem heat_unit {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (1:ℝ) * heat n t) := by
  simpa only [one_mul] using heat_sum ht

theorem heat_linear {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((n:ℝ)+1) * heat n t) (scale t ^ 2) := by
  have h := heat_cauchy (f := fun _ => 1) (g := fun _ => 1) (heat_unit ht) (heat_unit ht)
  simpa [heat_total ht,pow_two] using h

theorem partialL_heat {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => partialL n * heat n t) (F t * scale t) := by
  have hs : Summable (fun n : ℕ => (liouville n : ℝ) * heat n t) := by
    refine Summable.of_norm_bounded (heat_sum ht) fun n => ?_
    have hp : 0 ≤ heat n t := (exp_pos _).le
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_left hp (liouville_abs n)
  have h := heat_cauchy (f := fun n => (liouville n : ℝ)) (g := fun _ => 1) hs (heat_unit ht)
  rw [F_series ht]
  simpa only [one_mul,mul_one,partialL_range,Int.cast_sum,heat_total ht] using h

theorem addPair_heat {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => addPair n * heat n t) ((F t * scale t)^2) := by
  have h := partialL_heat ht
  have h2 := heat_cauchy (f := partialL) (g := partialL) h.summable h.summable
  rw [h.tsum_eq,← pow_two] at h2
  exact h2

theorem scale_double {t : ℝ} (ht : 0 < t) : scale (t/2) ≤ 2 * scale t := by
  have hl := exp_lt_one_iff.mpr (by linarith : -(t/2) < 0)
  have ht' := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hd : exp (-t) = exp (-(t/2))^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [scale,scale,← one_div,← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr ht'),hd]
  nlinarith [sq_nonneg (1-exp (-(t/2)))]

end PairGate

#print axioms PairGate.heat_linear
#print axioms PairGate.partialL_heat
#print axioms PairGate.addPair_heat
#print axioms PairGate.scale_double
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

theorem damp_power {a t : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t)
    (n : ℕ) : (n:ℝ)^a * heat n (t/4) ≤ 4*t^(-a) := by
  have hp : 0 ≤ (n:ℝ)*t := by positivity
  have hc : ((n:ℝ)*t)^a ≤ (n:ℝ)*t+1 := by
    rcases le_total ((n:ℝ)*t) 1 with h|h
    · exact (Real.rpow_le_one hp h ha.le).trans (le_add_of_nonneg_left hp)
    · have h1 := Real.rpow_le_rpow_of_exponent_le h ha'.le
      rw [Real.rpow_one] at h1
      linarith
  have hb : ((n:ℝ)*t)^a ≤ 4 * exp ((n:ℝ)*t/4) := by
    linarith only [hc,Real.add_one_le_exp ((n:ℝ)*t/4)]
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [heat, mul_right_comm, ← Real.mul_rpow (by positivity) ht.le]
  calc
    _ ≤ 4 * exp ((n:ℝ)*t/4) * exp (-(n:ℝ)*(t/4)) :=
      mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = 4 := by rw [mul_assoc,← Real.exp_add,show (n:ℝ)*t/4+ -(n:ℝ)*(t/4)=0 by ring,
      Real.exp_zero,mul_one]

theorem weight_pair {a t K : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (hK : 0 < K)
    (n : ℕ) (h : addPair n ≤ (K*(n:ℝ)^a)^2 * ((n:ℝ)+1)) :
    addPair n * heat n t ≤ (4*K*t^(-a))^2 * (((n:ℝ)+1)*heat n (t/2)) := by
  have hq : heat n (t/4)^2 * heat n (t/2) = heat n t := by
    simp only [heat,pow_two,← Real.exp_add]
    congr 1
    ring
  have hb : K*((n:ℝ)^a * heat n (t/4)) ≤ 4*K*t^(-a) := by
    simpa only [← mul_assoc,mul_comm K (4:ℝ)] using
      mul_le_mul_of_nonneg_left (damp_power ha ha' ht n) hK.le
  calc
    _ ≤ (K*(n:ℝ)^a)^2 * ((n:ℝ)+1) * heat n t :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = (K*((n:ℝ)^a * heat n (t/4)))^2 * (((n:ℝ)+1)*heat n (t/2)) := by
      rw [← hq]
      ring
    _ ≤ _ := by
      have hp : 0 < heat n (t/4) := exp_pos _
      have hp' : 0 < heat n (t/2) := exp_pos _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)

end PairGate

#print axioms PairGate.damp_power
#print axioms PairGate.weight_pair
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

theorem transform_of_pair {a K : ℝ} (ha : 0 < a) (ha' : a < 1) (hK : 0 < K)
    (h : ∀ n : ℕ, addPair n ≤ (K*(n:ℝ)^a)^2 * ((n:ℝ)+1)) (t : ℝ) (ht : 0 < t) :
    |F t| ≤ 8*K*t^(-a) := by
  have h1 := addPair_heat ht
  have h2 := (heat_linear (half_pos ht)).mul_left ((4*K*t^(-a))^2)
  have h3 := h1.summable.tsum_le_tsum
      (fun n => weight_pair ha ha' ht hK n (h n)) h2.summable
  rw [h1.tsum_eq,h2.tsum_eq] at h3
  have hs := scale_pos ht
  have hx : (|F t| * scale t)^2 ≤ (8*K*t^(-a) * scale t)^2 := by
    rw [mul_pow, sq_abs, ← mul_pow]
    calc
      _ ≤ (4*K*t^(-a))^2 * scale (t/2)^2 := h3
      _ ≤ (4*K*t^(-a))^2 * (2 * scale t)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos (half_pos ht)).le
          (scale_double ht) 2) (sq_nonneg _)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hs
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  exact hx

theorem right_of_pair {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) (h : PairBound b) :
    RightFree b := by
  intro s hs
  obtain ⟨a,ha,hq⟩ := exists_between (lt_min hs hb')
  have hp : 0 < a := by linarith
  have h1 := hq.trans_le (min_le_right _ _)
  have h2 := hq.trans_le (min_le_left _ _)
  obtain ⟨K,hK,hf⟩ := h a ha h1
  have hv : VEstimate (1-a) := by
    apply V_of_one_sided (by linarith) (by linarith) (show 0 < 8*K by positivity)
    intro t ht
    rw [show 1-a-1 = -a by ring]
    exact (le_abs_self _).trans (transform_of_pair hp h1 hK hf t ht)
  exact right_of_V (by linarith) (by linarith) hv s (by linarith)

end PairGate

#print axioms PairGate.transform_of_pair
#print axioms PairGate.right_of_pair
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

theorem pair_of_prefix {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => liouville n) b) : PairBound b := by
  intro a ha _
  obtain ⟨K,hK,hf⟩ := h a ha
  have hp : 0 < a := by linarith
  refine ⟨K*(2:ℝ)^a,by positivity,fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl|hn
  · simp [addPair,partialL_zero,Real.zero_rpow hp.ne']
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he (i : ℕ) (hi : i ≤ n) : |partialL i| ≤ K*(2:ℝ)^a*(n:ℝ)^a := by
    rw [partialL_range,mul_assoc,← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    have hi' : (i:ℝ) ≤ n := Nat.cast_le.mpr hi
    exact (hf i).trans (mul_le_mul_of_nonneg_left
       (Real.rpow_le_rpow (by positivity) (by linarith) hp.le) hK.le)
  calc
    _ ≤ ∑ _i ∈ range (n+1), (K*(2:ℝ)^a*(n:ℝ)^a)^2 := by
      refine sum_le_sum fun i hi => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul,sq]
      exact mul_le_mul (he i (Nat.le_of_lt_succ (mem_range.mp hi))) (he _ (Nat.sub_le _ _))
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_comm]

theorem right_iff_pair {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ PairBound b :=
  ⟨fun h => pair_of_prefix hb (liouville_power hb hb' h),right_of_pair hb hb'⟩

theorem RH_iff_pair : RiemannHypothesis ↔ PairBound (1/2) :=
  ⟨fun h => (right_iff_pair le_rfl (by norm_num)).mp (right_of_RH h),
    fun h => RH_of_right (right_of_pair le_rfl (by norm_num) h)⟩

theorem W_iff_pair : W ↔ PairBound (1/2) := W_iff_RH.trans RH_iff_pair

#check addPair
#check PairBound
#check W_iff_pair

end PairGate

#print axioms PairGate.pair_of_prefix
#print axioms PairGate.right_iff_pair
#print axioms PairGate.RH_iff_pair
#print axioms PairGate.W_iff_pair
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

def pairInt (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), (∑ i ∈ range (k+1), liouville i) *
    (∑ j ∈ range (n-k+1), liouville j)

def PairTest : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ L : ℕ, ∀ n ≥ L, (max (pairInt n) 0)^m ≤ (n:ℤ)^(2*m+1)

theorem pairInt_cast (n : ℕ) : (pairInt n : ℝ) = addPair n := by
  unfold pairInt addPair
  rw [Int.cast_sum]
  exact sum_congr rfl fun k _ => by rw [Int.cast_mul,partialL_range,partialL_range]

theorem pairInt_iff {m n : ℕ} (hm : 1 ≤ m) :
    (max (pairInt n) 0)^m ≤ (n:ℤ)^(2*m+1) ↔
      addPair n ≤ (n:ℝ)^(2+1/(m:ℝ)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (2+1/(m:ℝ))*(m:ℝ) = ((2*m+1:ℕ):ℝ) := by
    push_cast
    field_simp
  have hr : ((n:ℝ)^(2+1/(m:ℝ)))^m = (n:ℝ)^(2*m+1) := by
    rw [← Real.rpow_mul_natCast (by positivity),he,Real.rpow_natCast]
  rw [← Int.cast_le (R := ℝ), Int.cast_pow,Int.cast_max,Int.cast_zero, pairInt_cast,
    Int.cast_pow,Int.cast_natCast,← hr,pow_le_pow_iff_left₀ (le_max_right _ _)
      (by positivity) (show m ≠ 0 by omega),max_le_iff,and_iff_left (by positivity)]

theorem addPair_basic (n : ℕ) : addPair n ≤ (n:ℝ)^2 * ((n:ℝ)+1) := by
  calc
    _ ≤ ∑ _i ∈ range (n+1), (n:ℝ)^2 := by
      refine sum_le_sum fun i hi => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul,sq]
      exact mul_le_mul ((partialL_bound _).trans
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))))
        ((partialL_bound _).trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_comm]

theorem pair_major {a K x : ℝ} (hx : 0 < x) :
    (K*x^a)^2*x = K^2*x^(2*a+1) := by
  rw [mul_pow,mul_assoc, ← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat,
    mul_comm a (2:ℝ),Real.rpow_add hx _ (1:ℝ),Real.rpow_one]

end PairGate

#print axioms PairGate.pairInt_cast
#print axioms PairGate.pairInt_iff
#print axioms PairGate.addPair_basic
#print axioms PairGate.pair_major
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

theorem test_of_pair (h : PairBound (1/2)) : PairTest := by
  intro m hm
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := by linarith
  let u : ℝ := 1/(2*m)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1/2 := by
    unfold u
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let a : ℝ := 1/2+u/2
  have he : 2+1/(m:ℝ) = u+(2*a+1) := by
    unfold a u
    field_simp
    ring
  obtain ⟨K,_,hK⟩ := h a (by unfold a; linarith) (by unfold a; linarith)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (2*K^2))
  refine ⟨max L 1,fun n hn => (pairInt_iff hm).mpr ?_⟩
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
  have hx' : 0 < (n:ℝ) := by linarith
  calc
    _ ≤ (K*(n:ℝ)^a)^2*((n:ℝ)+1) := hK n
    _ ≤ (K*(n:ℝ)^a)^2*((n:ℝ)+n) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 2*K^2*(n:ℝ)^(2*a+1) := by
      rw [mul_add,pair_major hx']
      ring
    _ ≤ (n:ℝ)^u*(n:ℝ)^(2*a+1) := mul_le_mul_of_nonneg_right
      (hL n ((le_max_left _ _).trans hn)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx',he]

end PairGate

#print axioms PairGate.test_of_pair
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate

namespace PairGate

theorem pair_of_test (h : PairTest) : PairBound (1/2) := by
  intro a ha _
  have ha' : 0 < 2*a-1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(2*a-1))
  have hp : 0 < (m:ℝ) := (by positivity : 0 < 1/(2*a-1)).trans hm
  have hm' : 1 ≤ m := by
    have h0 : 0 < m := by exact_mod_cast hp
    omega
  have he : 2+1/(m:ℝ) ≤ 2*a+1 := by
    have h1 := (div_lt_iff₀ ha').mp hm
    have h2 : 1/(m:ℝ) < 2*a-1 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith
  obtain ⟨L,hL⟩ := h m hm'
  refine ⟨(L:ℝ)+1,by positivity,fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (addPair_basic 0).trans (by rw [Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]; positivity)
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hx' : 0 < (n:ℝ) := by linarith
  have hK : 1 ≤ (L:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg L)
  by_cases hq : L ≤ n
  · calc
      _ ≤ (n:ℝ)^(2+1/(m:ℝ)) := (pairInt_iff hm').mp (hL n hq)
      _ ≤ (n:ℝ)^(2*a+1) := Real.rpow_le_rpow_of_exponent_le hx he
      _ ≤ ((L:ℝ)+1)^2*(n:ℝ)^(2*a+1) := le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ hK)
      _ = (((L:ℝ)+1)*(n:ℝ)^a)^2*n := (pair_major hx').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · refine (addPair_basic n).trans ?_
    have h1 : (n:ℝ) ≤ L := Nat.cast_le.mpr (by omega)
    have h2 : (n:ℝ) ≤ ((L:ℝ)+1)*(n:ℝ)^a := (show (n:ℝ) ≤ L+1 by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by linarith)))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)

theorem RH_iff_test : RiemannHypothesis ↔ PairTest :=
  RH_iff_pair.trans ⟨test_of_pair,pair_of_test⟩

theorem W_iff_test : W ↔ PairTest := W_iff_RH.trans RH_iff_test

#check pairInt
#check PairTest
#check W_iff_test

end PairGate

#print axioms PairGate.pair_of_test
#print axioms PairGate.RH_iff_test
#print axioms PairGate.W_iff_test
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def thin (t : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else heat n t

def row (t : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else F (n*t)

def theta (t : ℝ) := ∑' k : ℕ, thin t (k*k)

def oscill (t : ℝ) := theta t - 2 * theta (2*t)

theorem thin_double {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ => thin t (p.1*p.2) * (liouville p.2 : ℝ)) := by
  have hh := (heat_sum ht).norm
  have hd := (summable_mul_of_summable_norm hh hh).mul_left (exp t)
  apply Summable.of_norm_bounded hd
  rintro ⟨a,b⟩
  change ‖thin t (a*b) * (liouville b : ℝ)‖ ≤ exp t * (heat a t * heat b t)
  rcases eq_or_ne (a*b) 0 with h|h
  · rw [thin,if_pos h,zero_mul,norm_zero]
    unfold heat
    positivity
  have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
  have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
  have h1 : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a from ha)
  have h2 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
  rw [thin,if_neg h,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ heat (a*b) t
    from (exp_pos _).le)]
  refine (mul_le_of_le_one_right (exp_pos _).le (liouville_abs b)).trans ?_
  unfold heat
  rw [← Real.exp_add, ← Real.exp_add, Nat.cast_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) ht.le]

theorem row_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    row t n = ∑' b : ℕ, thin t (n*b) * (liouville b : ℝ) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [row,thin]
  rw [row,if_neg hn,F_series (by positivity)]
  refine tsum_congr fun b => ?_
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rw [thin,if_neg (mul_ne_zero hn hb),heat,heat,Nat.cast_mul,
      show -(b:ℝ)*(n*t) = -((n:ℝ)*b)*t by ring,mul_comm]

theorem row_sum {t : ℝ} (ht : 0 < t) : HasSum (row t) (theta t) := by
  have hh := thin_double ht
  rw [show row t = fun n => ∑' b : ℕ, thin t (n*b) * (liouville b : ℝ) by
        funext n; exact row_eq ht n]
  exact hh.prod.hasSum_iff.mpr (square_transfer (thin t) (by simp [thin]) hh)

theorem oscill_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => F (((2*j+1:ℕ):ℝ)*t) - F (((2*j+2:ℕ):ℝ)*t)) (oscill t) := by
  have hs := (row_sum ht).summable
  have he : Summable (fun j : ℕ => row t (2*j)) :=
    hs.comp_injective (by intro i j hij; change 2*i = 2*j at hij; omega)
  have ho : Summable (fun j : ℕ => row t (2*j+1)) :=
    hs.comp_injective (by intro i j hij; change 2*i+1 = 2*j+1 at hij; omega)
  have hE : (∑' j : ℕ, row t (2*j)) = theta (2*t) := by
    rw [← (row_sum (show 0 < 2*t by positivity)).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [row, show 2*(j:ℝ)*t = (j:ℝ)*(2*t) by ring]
  have hO := tsum_even_add_odd (f := row t) he ho
  rw [hE,(row_sum ht).tsum_eq] at hO
  have he' : HasSum (fun j : ℕ => row t (2*j+2)) (theta (2*t)) := by
    have hzero : row t (2*0) = 0 := by simp [row]
    rw [he.tsum_eq_zero_add,hzero,zero_add] at hE
    simpa only [mul_add,mul_one] using ((summable_nat_add_iff 1).mpr he).hasSum_iff.mpr hE
  have ho' : HasSum (fun j : ℕ => row t (2*j+1)) (theta t-theta (2*t)) :=
    ho.hasSum_iff.mpr (by linarith)
  have h := ho'.sub he'
  rw [show theta t-theta (2*t)-theta (2*t) = oscill t by unfold oscill; ring] at h
  simpa [row] using h

end WaveGate

#print axioms WaveGate.thin_double
#print axioms WaveGate.row_eq
#print axioms WaveGate.row_sum
#print axioms WaveGate.oscill_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem F_cont : ContinuousOn F (Set.Ioi 0) := by
  intro t ht
  have hp : 0 < t := ht
  have hc : ContinuousOn (fun y => ∑' n : ℕ, (liouville n : ℝ)*heat n y) (Set.Ioi (t/2)) := by
    refine continuousOn_tsum (f := fun n y => (liouville n : ℝ)*heat n y) ?_
      (heat_sum (half_pos hp)) ?_
    · intro n
      unfold heat
      fun_prop
    · intro n x hx
      have hx' : t/2 < x := hx
      have h0 : 0 ≤ heat n x := (exp_pos _).le
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0]
      refine (mul_le_of_le_one_left h0 (liouville_abs n)).trans ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx'.le
        (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have h1 := hc.congr (fun x hx => F_series ((half_pos hp).trans hx))
  exact (h1.continuousAt (isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (t/2)
    from half_lt_self hp))).continuousWithinAt

def mass (a : ℝ) := ∑' k : ℕ, 1/(k:ℝ)^(2*a)

theorem mass_zero (a : ℝ) : 0 ≤ mass a := tsum_nonneg fun i => by positivity

theorem theta_term {a t : ℝ} (ha : 1/2 < a) (hb : a < 1)
    (ht : 0 < t) (k : ℕ) :
    |thin t (k*k)| ≤ (1/(k:ℝ)^(2*a))*t^(-a) := by
  rcases eq_or_ne k 0 with rfl|hk
  · rw [thin,if_pos (by decide),abs_zero]
    positivity
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let u : ℝ := (k:ℝ)*k*t
  have hu : 0 < u := by unfold u; positivity
  have he : u^a ≤ exp u := by
    refine le_trans ?_ (Real.add_one_le_exp u)
    rcases le_total u 1 with h|h
    · exact (Real.rpow_le_one hu.le h (by linarith)).trans (le_add_of_nonneg_left hu.le)
    · have hm := Real.rpow_le_rpow_of_exponent_le h hb.le
      rw [Real.rpow_one] at hm
      linarith
  rw [thin,if_neg (mul_ne_zero hk hk),heat,Nat.cast_mul,neg_mul,
    abs_of_pos (exp_pos _), Real.exp_neg]
  have h : ((k:ℝ)*k*t)^a = (k:ℝ)^(2*a)*t^a := by
    rw [Real.mul_rpow (by positivity) ht.le, Real.rpow_mul hk'.le,Real.rpow_two,sq]
  rw [Real.rpow_neg ht.le,one_div,← mul_inv,← h]
  simpa only [one_div,u] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu a) he

end WaveGate

#print axioms WaveGate.F_cont
#print axioms WaveGate.mass_zero
#print axioms WaveGate.theta_term
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem theta_bound {a t : ℝ} (ha : 1/2 < a) (hb : a < 1) (ht : 0 < t) :
    |theta t| ≤ mass a * t^(-a) := by
  have h : Summable (fun k : ℕ => 1/(k:ℝ)^(2*a)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hh := h.mul_right (t^(-a))
  have he (k : ℕ) : ‖thin t (k*k)‖ ≤ (1/(k:ℝ)^(2*a))*t^(-a) := by
    rw [Real.norm_eq_abs]
    exact theta_term ha hb ht k
  have hs : Summable (fun k : ℕ => thin t (k*k)) := Summable.of_norm_bounded hh he
  rw [theta,← Real.norm_eq_abs,mass,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum he hh)

theorem oscill_bound {a t : ℝ} (ha : 1/2 < a) (hb : a < 1) (ht : 0 < t) :
    |oscill t| ≤ 3 * mass a * t^(-a) := by
  have h1 := theta_bound ha hb ht
  have h2 := (theta_bound ha hb (show 0 < 2*t by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht
      (by linarith : t ≤ 2*t) (by linarith : -a ≤ 0)) (mass_zero a))
  rw [oscill]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end WaveGate

#print axioms WaveGate.theta_bound
#print axioms WaveGate.oscill_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def wedge (y : ℝ) (n : ℕ) := (n:ℝ) * (max (y-n) 0)^2 / y^2

def tooth (y : ℝ) := ∑' j : ℕ, (wedge y (2*j+1) - wedge y (2*j+2))

theorem wedge_zero {y : ℝ} {n : ℕ} (h : y ≤ n) : wedge y n = 0 := by
  simp [wedge,max_eq_right (sub_nonpos.mpr h)]

theorem wedge_major {y : ℝ} (hy : 0 < y) (n : ℕ) :
    0 ≤ wedge y n ∧ wedge y n ≤ n := by
  refine ⟨by unfold wedge; positivity,?_⟩
  rw [wedge,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_self y (Nat.cast_nonneg n)) hy.le) _) (Nat.cast_nonneg n)

theorem wedge_exact {y : ℝ} {n : ℕ} (hy : 0 < y) (h : (n:ℝ) ≤ y) :
    wedge y n * y^2 = (n:ℝ)*(y-n)^2 := by
  rw [wedge,max_eq_left (sub_nonneg.mpr h),div_mul_cancel₀ _ (by positivity)]

theorem tooth_fin (k : ℕ) {y : ℝ} (hy : 0 < y) (hk : 2*(k:ℝ) ≤ y) :
    (∑ j ∈ range k, (wedge y (2*j+1) - wedge y (2*j+2))) * y^2 =
      (k:ℝ)*(k+1-(y-2*k-1)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have ho : ((2*k+1:ℕ):ℝ) ≤ y := by push_cast; linarith
    have he : ((2*k+2:ℕ):ℝ) ≤ y := by push_cast; linarith
    rw [sum_range_succ,add_mul,ih (by linarith),sub_mul,wedge_exact hy ho,wedge_exact hy he]
    push_cast
    ring

theorem tooth_tail {k : ℕ} {y : ℝ} (hk : y ≤ 2*(k:ℝ)+2) :
    HasSum (fun j : ℕ => wedge y (2*j+1) - wedge y (2*j+2))
      ((∑ j ∈ range k, (wedge y (2*j+1) - wedge y (2*j+2))) + wedge y (2*k+1)) := by
  have he : wedge y (2*k+2) = 0 := wedge_zero (by push_cast; exact hk)
  rw [show (∑ j ∈ range k, (wedge y (2*j+1) - wedge y (2*j+2))) + wedge y (2*k+1) =
     ∑ j ∈ range (k+1), (wedge y (2*j+1) - wedge y (2*j+2)) by
        rw [sum_range_succ,he,sub_zero]]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have h : (k:ℝ)+1 ≤ j := by exact_mod_cast (le_of_not_gt (mt mem_range.mpr hj))
  rw [wedge_zero (n := 2*j+1) (by push_cast; linarith),
      wedge_zero (n := 2*j+2) (by push_cast; linarith),sub_zero]

theorem tooth_sum (y : ℝ) :
    HasSum (fun j : ℕ => wedge y (2*j+1) - wedge y (2*j+2)) (tooth y) := by
  let k := ⌊y/2⌋₊
  have h : y/2 < (k:ℝ)+1 := Nat.lt_floor_add_one (y/2)
  exact (tooth_tail (k := k) (y := y) (by linarith)).summable.hasSum

end WaveGate

#print axioms WaveGate.wedge_zero
#print axioms WaveGate.wedge_major
#print axioms WaveGate.wedge_exact
#print axioms WaveGate.tooth_fin
#print axioms WaveGate.tooth_tail
#print axioms WaveGate.tooth_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem tooth_pin {k : ℕ} {y : ℝ} (hy : 0 < y) (hl : 2*(k:ℝ) ≤ y)
    (hu : y ≤ 2*(k:ℝ)+2) :
    (k:ℝ)^2 ≤ tooth y * y^2 ∧ tooth y * y^2 ≤ ((k:ℝ)+1)^2 := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have he := (tooth_sum y).unique (tooth_tail hu)
  rw [he,add_mul,tooth_fin k hy hl]
  have hs : (y-2*(k:ℝ)-1)^2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ (y-2*(k:ℝ)-1)^2 := sq_nonneg _
  rcases le_total y ((2*k+1:ℕ):ℝ) with h|h
  · rw [wedge_zero h,zero_mul,add_zero]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hs hk]
    · nlinarith [mul_nonneg hk hs0]
  · rw [wedge_exact hy h]
    push_cast
    constructor
    · nlinarith [mul_nonneg hk hs0]
    · nlinarith [mul_le_mul_of_nonneg_left hs hk]

theorem tooth_control {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ tooth y ∧ |tooth y - 1/4| ≤ 4/y := by
  let k := ⌊y/2⌋₊
  have hp : 0 < y := by linarith
  have h1 : (k:ℝ) ≤ y/2 := Nat.floor_le (by positivity)
  have h2 : y/2 < (k:ℝ)+1 := Nat.lt_floor_add_one (y/2)
  obtain ⟨h3,h4⟩ := tooth_pin (k := k) hp (by linarith) (by linarith)
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
  have h6 := pow_le_pow_left₀ (by positivity) h2.le 2
  constructor
  · exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h3) (by positivity)
  · have he : 4/y * y^2 = 4*y := by field_simp
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      rw [neg_mul,he]
      nlinarith
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      rw [he]
      nlinarith

theorem tooth_high {y : ℝ} (hy : 32 ≤ y) : 1/8 ≤ tooth y := by
  have hh := (abs_le.mp (tooth_control (y := y) (by linarith)).2).1
  have hl : 4/y ≤ 1/8 := (div_le_iff₀ (by linarith : 0 < y)).mpr (by linarith)
  linarith

end WaveGate

#print axioms WaveGate.tooth_pin
#print axioms WaveGate.tooth_control
#print axioms WaveGate.tooth_high
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem F_fast {v : ℝ} (hv : 0 < v) : |F v| ≤ 27/v^3 := by
  have hp := Real.exp_pos (-v)
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have he : 1+v^3/27 ≤ exp v := by
    have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (v/3)) 3
    rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(v/3) = v by push_cast; ring] at h1
    nlinarith [sq_nonneg v]
  rw [F,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (G_envelope hp.le hu) hp.le).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (sub_pos.mpr hu) (by positivity)]
  have h := mul_le_mul_of_nonneg_left he hp.le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

def tap (x v : ℝ) := (max (v-x) 0)^2 / v^2

theorem tap_range {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    0 ≤ tap x v ∧ tap x v ≤ 1 := by
  refine ⟨by unfold tap; positivity,?_⟩
  rw [tap,div_le_one (by positivity)]
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_self v hx.le) hv.le) _

def orig (x : ℝ) (n : ℕ) (u : ℝ) := F (n*u) * tap x u / u^2
def stretch (x : ℝ) (n : ℕ) (v : ℝ) := F v * wedge (v/x) n / v^2
def wash (x v : ℝ) := F v * tooth (v/x) / v^2
def raw (x u : ℝ) := oscill u * tap x u / u^2

theorem stretch_tap {x v : ℝ} (hx : 0 < x) (n : ℕ) :
    wedge (v/x) n = (n:ℝ) * tap (n*x) v := by
  have h : max (v/x-n) 0 = max (v-n*x) 0 / x := by
    rcases le_total (n*x) v with h|h
    · rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hx).mpr h)),
        max_eq_left (sub_nonneg.mpr h),sub_div,mul_div_cancel_right₀ _ hx.ne']
    · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hx).mpr h)),
        max_eq_right (sub_nonpos.mpr h),zero_div]
  rw [wedge,h,tap,div_pow,div_pow]
  rcases eq_or_ne v 0 with rfl|hv
  · simp
  field_simp

theorem stretch_zero {x v : ℝ} (hx : 0 < x) {n : ℕ} (hv : v ≤ n*x) :
    stretch x n v = 0 := by
  rw [stretch,wedge_zero ((div_le_iff₀ hx).mpr hv),mul_zero,zero_div]

end WaveGate

#print axioms WaveGate.F_fast
#print axioms WaveGate.tap_range
#print axioms WaveGate.stretch_tap
#print axioms WaveGate.stretch_zero
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def base (x v : ℝ) := (27/x^3) * (1/v^2)

theorem base_int {x : ℝ} (hx : 0 < x) :
    IntegrableOn (base x) (Ioi x) := by
  have h : IntegrableOn (fun v : ℝ => 27/x^3*v^(-(2:ℝ))) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) hx).const_mul (27/x^3)
  exact h.congr_fun (fun v hv => by
    change 27/x^3*v^(-(2:ℝ)) = base x v
    rw [base,Real.rpow_neg (hx.trans hv).le,Real.rpow_two,one_div]) measurableSet_Ioi

def Good (x : ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ContinuousOn (f n) (Ioi x) ∧
    ∀ v : ℝ, x < v → ‖f n v‖ ≤ 1/(n:ℝ)^2 * base x v

theorem F_shrink {n : ℕ} (hn : 1 ≤ n) {x v : ℝ} (hx : 0 < x) (hv : n*x ≤ v) :
    |F v| * (n:ℝ) ≤ 1/(n:ℝ)^2*(27/x^3) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h0 := mul_pos hp hx
  have h1 := (F_fast (h0.trans_le hv)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ h0.le hv 3))
  refine (mul_le_mul_of_nonneg_right h1 hp.le).trans ?_
  exact le_of_eq (by field_simp)

theorem orig_good {x : ℝ} (hx : 0 < x) : Good x (orig x) := by
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  constructor
  · have hc : ContinuousOn (fun v : ℝ => F (n*v)) (Ioi x) :=
      F_cont.comp (by fun_prop : ContinuousOn (fun v : ℝ => (n:ℝ)*v) (Ioi x))
        (fun _ hv => mul_pos hp (hx.trans hv))
    have hd : ContinuousOn (tap x) (Ioi x) := by
      unfold tap
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hv => pow_ne_zero _ (hx.trans hv).ne')
    exact (hc.mul hd).div (by fun_prop) (fun _ hv => pow_ne_zero _ (hx.trans hv).ne')
  intro v hv
  have hv' := hx.trans hv
  obtain ⟨hl,hu⟩ := tap_range hx hv'
  rw [orig, Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hl,
      abs_of_nonneg (sq_nonneg v),base,← mul_assoc,← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hu.trans hn') (abs_nonneg _)).trans
    (F_shrink hn hx (mul_le_mul_of_nonneg_left hv.le hp.le))

theorem stretch_good {x : ℝ} (hx : 0 < x) : Good x (stretch x) := by
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  constructor
  · have hc := F_cont.mono (Ioi_subset_Ioi hx.le)
    have hd : ContinuousOn (fun v => wedge (v/x) n) (Ioi x) := by
      unfold wedge
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
         (fun _ hv => pow_ne_zero _ (div_pos (hx.trans hv) hx).ne')
    exact (hc.mul hd).div (by fun_prop) (fun _ hv => pow_ne_zero _ (hx.trans hv).ne')
  intro v hv
  rcases le_total v (n*x) with h|h
  · rw [stretch_zero hx h,norm_zero,base]
    positivity
  obtain ⟨hl,hu⟩ := wedge_major (div_pos (hx.trans hv) hx) n
  rw [stretch,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hl,
      abs_of_nonneg (sq_nonneg v),base,← mul_assoc,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans (F_shrink hn hx h)) (sq_nonneg _)

end WaveGate

#print axioms WaveGate.base_int
#print axioms WaveGate.F_shrink
#print axioms WaveGate.orig_good
#print axioms WaveGate.stretch_good
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem Good.int {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ → ℝ} (h : Good x f)
    {n : ℕ} (hn : 1 ≤ n) : IntegrableOn (f n) (Ioi x) := by
  apply ((base_int hx).const_mul (1/(n:ℝ)^2)).mono'
    ((h n hn).1.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact (h n hn).2 _ hv

theorem pass {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ → ℝ} (h : Good x f)
    {g : ℝ → ℝ} (hs : ∀ v : ℝ, x < v →
        HasSum (fun j : ℕ => f (2*j+1) v - f (2*j+2) v) (g v)) :
    HasSum (fun j : ℕ => (∫ v in Ioi x, f (2*j+1) v) -
        ∫ v in Ioi x, f (2*j+2) v) (∫ v in Ioi x, g v) := by
  let d (j : ℕ) (v : ℝ) := f (2*j+1) v - f (2*j+2) v
  let b (j : ℕ) (v : ℝ) := (2*pweight 2 j) * base x v
  have hb : Summable (fun j => 2*pweight 2 j) := (pweight_sum (by norm_num : (1:ℝ)<2)).mul_left 2
  have hi : IntegrableOn (fun v => ∑' j, b j v) (Ioi x) := by
    simp only [b,tsum_mul_right]
    exact (base_int hx).const_mul _
  have he (j : ℕ) : (∫ v in Ioi x, f (2*j+1) v) - (∫ v in Ioi x, f (2*j+2) v) =
      ∫ v in Ioi x, d j v := (integral_sub (Good.int hx h (by omega : 1 ≤ 2*j+1))
        (Good.int hx h (by omega : 1 ≤ 2*j+2))).symm
  simp_rw [he]
  refine hasSum_integral_of_dominated_convergence (F := d) b ?_ ?_
    (Eventually.of_forall (fun v => hb.mul_right _)) hi ?_
  · intro j
    exact ((Good.int hx h (by omega : 1 ≤ 2*j+1)).sub
      (Good.int hx h (by omega : 1 ≤ 2*j+2))).aestronglyMeasurable
  · intro j
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hp : 0 ≤ base x v := by unfold base; positivity
    have hh (n : ℕ) (hn : j+1 ≤ n) : ‖f n v‖ ≤ pweight 2 j * base x v := by
      refine ((h n (by omega)).2 v hv).trans (mul_le_mul_of_nonneg_right ?_ hp)
      rw [pweight,Real.rpow_two]
      have hn' : (j:ℝ)+1 ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn' 2)
    refine (norm_sub_le _ _).trans ?_
    unfold b
    linarith [hh (2*j+1) (by omega),hh (2*j+2) (by omega)]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact hs v hv

end WaveGate

#print axioms WaveGate.Good.int
#print axioms WaveGate.pass
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem stretch_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    (∫ v in Ioi x, stretch x n v) = ∫ u in Ioi x, orig x n u := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h0 : x ≤ n*x := le_mul_of_one_le_left hx.le hn'
  have hs : ∀ v ∈ Ioi x \ Ioi ((n:ℝ)*x), stretch x n v = 0 :=
    fun _ hv => stretch_zero hx (le_of_not_gt hv.2)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi h0) hs,← integral_comp_mul_left_Ioi' (stretch x n) x hp,
        smul_eq_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : x < u := hu
  have hu' := hx.trans hu0
  have he : tap (n*x) (n*u) = tap x u := by
    rw [tap,tap,max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hu0.le hp.le)),
        max_eq_left (sub_nonneg.mpr hu0.le),← mul_sub]
    field_simp
  rw [stretch,stretch_tap hx,he,orig]
  field_simp

theorem transfer {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi x, wash x v) = ∫ u in Ioi x, raw x u := by
  have h1 := pass hx (stretch_good hx) (g := wash x) (by
    intro v _
    have hh := ((tooth_sum (v/x)).mul_left (F v)).div_const (v^2)
    simpa only [mul_sub,sub_div,stretch,wash] using hh)
  have h2 := pass hx (orig_good hx) (g := raw x) (by
    intro u hu
    have hh := ((oscill_sum (hx.trans hu)).mul_right (tap x u)).div_const (u^2)
    simpa only [sub_mul,sub_div,orig,raw] using hh)
  have ho (j : ℕ) := stretch_eq hx (by omega : 1 ≤ 2*j+1)
  have he (j : ℕ) := stretch_eq hx (by omega : 1 ≤ 2*j+2)
  simp_rw [ho,he] at h1
  exact h1.unique h2

end WaveGate

#print axioms WaveGate.stretch_eq
#print axioms WaveGate.transfer
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem square_int {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => 1/v^2) (Ioi x) := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) hx).congr_fun _ measurableSet_Ioi
  intro v hv
  change v^(-(2:ℝ)) = 1/v^2
  rw [Real.rpow_neg (hx.trans hv).le,Real.rpow_two,one_div]

theorem square_total {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi x, (1:ℝ)/v^2) = 1/x := by
  have he : (∫ v in Ioi x, (1:ℝ)/v^2) = ∫ v in Ioi x, v^(-(2:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    change 1/v^2 = v^(-(2:ℝ))
    rw [Real.rpow_neg (hx.trans hv).le,Real.rpow_two,one_div]
  rw [he,integral_Ioi_rpow_of_lt (by norm_num) hx,show -(2:ℝ)+1 = -1 by norm_num,
    Real.rpow_neg_one]
  ring

theorem wash_meas {x : ℝ} (hx : 0 < x) :
    AEStronglyMeasurable (wash x) (volume.restrict (Ioi x)) := by
  let f (n : ℕ) (v : ℝ) := ∑ j ∈ range n, (stretch x (2*j+1) v - stretch x (2*j+2) v)
  have hc (n : ℕ) : ContinuousOn (f n) (Ioi x) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((stretch_good hx (2*i+1) (by omega)).1).sub ((stretch_good hx (2*i+2) (by omega)).1)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hc n).aestronglyMeasurable measurableSet_Ioi) ?_
  apply Eventually.of_forall
  intro v
  have hh := ((tooth_sum (v/x)).mul_left (F v)).div_const (v^2)
  have he : HasSum (fun j : ℕ => stretch x (2*j+1) v - stretch x (2*j+2) v)
      (wash x v) := by simpa only [mul_sub,sub_div,stretch,wash] using hh
  exact he.tendsto_sum_nat

theorem wash_int {x : ℝ} (hx : 0 < x) : IntegrableOn (wash x) (Ioi x) := by
  apply ((square_int hx).const_mul (1/x * 5)).mono' (wash_meas hx)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  have h : x < v := hv
  have hp := hx.trans h
  have h1 : 1 ≤ v/x := (one_le_div hx).mpr h.le
  obtain ⟨hl,hu⟩ := tooth_control h1
  have h2 : tooth (v/x) ≤ 5 := by
    have hm : 4/(v/x) ≤ 4 := div_le_self (by norm_num) h1
    linarith [(abs_le.mp hu).2]
  rw [wash, Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sq_nonneg v),
    ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul ((F_envelope hp).trans (one_div_le_one_div_of_le hx h.le)) h2 hl (by positivity))
    (sq_nonneg _)

end WaveGate

#print axioms WaveGate.square_int
#print axioms WaveGate.square_total
#print axioms WaveGate.wash_meas
#print axioms WaveGate.wash_int
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def test (x : ℝ) := ∫ v in Ioi x, wash x v

theorem test_bound {a x : ℝ} (ha : 1/2 < a) (hb : a < 1) (hx : 0 < x) :
    |test x| ≤ 3*mass a*x^(-a)*(1/x) := by
  have hm := mass_zero a
  let g (u : ℝ) := 3*mass a*x^(-a)*(1/u^2)
  have hi : IntegrableOn g (Ioi x) := (square_int hx).const_mul _
  have h : ∀ᵐ u ∂volume.restrict (Ioi x), ‖raw x u‖ ≤ g u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have h : x < u := hu
    have hp := hx.trans h
    obtain ⟨hl,hu'⟩ := tap_range hx hp
    have hh := (oscill_bound ha hb hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx h.le (show -a ≤ 0 by linarith)) (by positivity))
    unfold raw g
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sq_nonneg u),
      ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) hu').trans hh) (sq_nonneg _)
  rw [test,transfer hx,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi h).trans ?_
  unfold g
  rw [integral_const_mul,square_total hx]

theorem wash_sub {x t v : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hv : t ≤ v)
    {A : ℝ} (ha : 0 ≤ A) (hf : |F v| ≤ 2*A*v) :
    ‖wash x v - wash t v‖ ≤ 16*A*t*(1/v^2) := by
  have ht := hx.trans_le hxt
  have hp := ht.trans_le hv
  have h1 := (tooth_control ((one_le_div hx).mpr (hxt.trans hv))).2
  have h2 := (tooth_control ((one_le_div ht).mpr hv)).2
  have hh : |tooth (v/x)-tooth (v/t)| ≤ 8*t/v := by
    rw [div_div_eq_mul_div] at h1 h2
    have h0 := abs_sub_le (tooth (v/x)) (1/4) (tooth (v/t))
    rw [abs_sub_comm (1/4:ℝ)] at h0
    have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxt
      (by norm_num : (0:ℝ) ≤ 4)) hp.le
    rw [show 8*t/v=4*t/v+4*t/v by ring]
    linarith
  rw [wash,wash,← sub_div,← mul_sub,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg v),← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul hf hh (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

end WaveGate

#print axioms WaveGate.test_bound
#print axioms WaveGate.wash_sub
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def localTest (x t : ℝ) := ∫ v in Ioc x t, wash x v

theorem tail_error {x t A : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : 0 ≤ A) (hf : ∀ v : ℝ, t ≤ v → |F v| ≤ 2*A*v) :
    |test x - localTest x t - test t| ≤ 16*A := by
  have ht := hx.trans_le hxt
  have hi := wash_int hx
  have hi' := hi.mono_set (Ioi_subset_Ioi hxt)
  have he : test x - localTest x t = ∫ v in Ioi t, wash x v := by
    rw [test,localTest,← Ioi_sdiff_Ioi,setIntegral_sdiff measurableSet_Ioi hi
      (Ioi_subset_Ioi hxt)]
    ring
  rw [he,test,← integral_sub hi' (wash_int ht),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((square_int ht).const_mul (16*A*t)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : t ≤ v := le_of_lt hv
    exact wash_sub hx hxt hv' ha (hf v hv')
  · rw [integral_const_mul,square_total ht]
    exact le_of_eq (by field_simp)

theorem local_small {x t A a : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (hA : 0 ≤ A) (hf : ∀ v : ℝ, t ≤ v → |F v| ≤ 2*A*v)
    (ha : 1/2 < a) (hb : a < 1) :
    |localTest x t| ≤ 16*A + 6*mass a*x^(-a)*(1/x) := by
  have ht := hx.trans_le hxt
  have hm := mass_zero a
  have h := (abs_le.mp (tail_error hx hxt hA hf))
  have h1 := abs_le.mp (test_bound ha hb hx)
  have h2 := abs_le.mp ((test_bound ha hb ht).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx hxt (show -a ≤ 0 by linarith)) (by positivity))
      (one_div_le_one_div_of_le hx hxt) (by positivity) (by positivity)))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end WaveGate

#print axioms WaveGate.tail_error
#print axioms WaveGate.local_small
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem side {x t : ℝ} (hx : 0 < x) (hn : ∀ v : ℝ, x ≤ v → v ≤ t → F v ≠ 0) :
    ∃ d : ℝ, |d| = 1 ∧ ∀ v : ℝ, x ≤ v → v ≤ t → d * F v = |F v| := by
  rcases le_total 0 (F x) with h|h
  · refine ⟨1,abs_one,fun v hl hu => ?_⟩
    rw [one_mul]
    refine (abs_of_nonneg ?_).symm
    by_contra! hv
    have hc : ContinuousOn F (Set.Icc x v) := F_cont.mono (fun _ hw => hx.trans_le hw.1)
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hl hc (show 0 ∈ Set.Icc (F v) (F x) from ⟨hv.le,h⟩)
    exact hn w hw.1 (hw.2.trans hu) he
  · refine ⟨-1,by norm_num,fun v hl hu => ?_⟩
    rw [neg_one_mul]
    refine (abs_of_nonpos ?_).symm
    by_contra! hv
    have hc : ContinuousOn F (Set.Icc x v) := F_cont.mono (fun _ hw => hx.trans_le hw.1)
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc hl hc (show 0 ∈ Set.Icc (F x) (F v) from ⟨h,hv.le⟩)
    exact hn w hw.1 (hw.2.trans hu) he

theorem local_pos {x t A : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hf : ∀ v : ℝ, x ≤ v → v ≤ t → A*v/4 ≤ |F v|) :
    (∫ v in Ioc x t, |wash x v|) = |localTest x t| := by
  obtain ⟨d,hd,h⟩ := side hx (t := t) (fun v hl hu => by
    have hp := hx.trans_le hl
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) (hf v hl hu)))
  have he : (∫ v in Ioc x t, |wash x v|) = d * localTest x t := by
    rw [localTest,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have ht := (tooth_control ((one_le_div hx).mpr hv.1.le)).1
    rw [wash,abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sq_nonneg v),
        mul_div_assoc',← mul_assoc,h v hv.1.le hv.2]
  have hh : 0 ≤ d * localTest x t := by rw [← he]; exact integral_nonneg fun _ => abs_nonneg _
  rw [he,← abs_of_nonneg hh,abs_mul,hd,one_mul]

end WaveGate

#print axioms WaveGate.side
#print axioms WaveGate.local_pos
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem local_large {x t A : ℝ} (hx : 0 < x) (hxt : 32*x ≤ t) (hA : 0 < A)
    (hf : ∀ v : ℝ, x ≤ v → v ≤ t → A*v/4 ≤ |F v|) :
    A/32 * log (t/(32*x)) ≤ |localTest x t| := by
  have hx' : 0 < 32*x := by positivity
  have ht : 0 < t := hx'.trans_le hxt
  have hle : x ≤ 32*x := by linarith
  have hi : IntegrableOn (fun v : ℝ => |wash x v|) (Ioc x t) :=
    ((wash_int hx).mono_set Ioc_subset_Ioi_self).abs
  have hm : Ioc (32*x) t ⊆ Ioc x t := Set.Ioc_subset_Ioc_left hle
  have hh : IntegrableOn (fun v : ℝ => 1/v) (Ioc (32*x) t) := by
    have hc : ContinuousOn (fun v : ℝ => 1/v) (Set.Icc (32*x) t) :=
      continuousOn_const.div continuousOn_id (fun _ hv => (hx'.trans_le hv.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← local_pos hx hA hf,← integral_one_div_of_pos hx' ht,
      intervalIntegral.integral_of_le hxt,← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hv => hm hv))
  apply integral_mono_ae (hh.const_mul _) (hi.mono_set hm)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  have hl := hle.trans hv.1.le
  have hp := hx.trans_le hl
  have h1 := tooth_high ((le_div_iff₀ hx).mpr hv.1.le)
  rw [wash,abs_div,abs_mul,abs_of_nonneg (by linarith : 0 ≤ tooth (v/x)),
       abs_of_nonneg (sq_nonneg v)]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul (hf v hl hv.2) h1 (by norm_num) (abs_nonneg _)) (sq_nonneg v))
  exact le_of_eq (by field_simp; ring)

def width := 32 * exp 576

theorem width_base : 32 ≤ width :=
  le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by norm_num))

theorem width_pos : 0 < width := lt_of_lt_of_le (by norm_num) width_base

theorem cone_bound {x t A a : ℝ} (hx : 0 < x) (ht : t = width*x) (hA : 0 < A)
    (hf : ∀ v : ℝ, x ≤ v → v ≤ t → A*v/4 ≤ |F v|)
    (hg : ∀ v : ℝ, t ≤ v → |F v| ≤ 2*A*v)
    (ha : 1/2 < a) (hb : a < 1) :
    A ≤ 3*mass a*x^(-a)*(1/x) := by
  have hxt : 32*x ≤ t := by rw [ht]; exact mul_le_mul_of_nonneg_right width_base hx.le
  have hh := local_large hx hxt hA hf
  have he : t/(32*x) = exp 576 := by
    rw [ht,width]
    field_simp
  rw [he,Real.log_exp] at hh
  have hl := local_small hx (show x ≤ t by linarith) hA.le hg ha hb
  linarith

end WaveGate

#print axioms WaveGate.local_large
#print axioms WaveGate.width_base
#print axioms WaveGate.width_pos
#print axioms WaveGate.cone_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def size (t : ℝ) := |F t| * scale t

theorem size_pos {t : ℝ} (ht : 0 < t) : 0 ≤ size t :=
  mul_nonneg (abs_nonneg _) (scale_pos ht).le

theorem size_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => addPair n * heat n t) (size t ^ 2) := by
  rw [size,mul_pow,sq_abs,← mul_pow]
  exact addPair_heat ht

theorem heat_down {u v : ℝ} (huv : u ≤ v) (n : ℕ) : heat n v ≤ heat n u :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr (Nat.cast_nonneg n)))

theorem weight_total {a t K : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (hK : 0 < K)
    (n : ℕ) :
    (K*(n:ℝ)^a)^2 * ((n:ℝ)+1) * heat n t ≤ (4*K*t^(-a))^2 * (((n:ℝ)+1)*heat n (t/2)) := by
  have hq : heat n (t/4)^2 * heat n (t/2) = heat n t := by
    simp only [heat,pow_two,← Real.exp_add]
    congr 1
    ring
  have hb : K*((n:ℝ)^a * heat n (t/4)) ≤ 4*K*t^(-a) := by
    simpa only [← mul_assoc,mul_comm K (4:ℝ)] using
      mul_le_mul_of_nonneg_left (damp_power ha ha' ht n) hK.le
  calc
    _ = (K*((n:ℝ)^a * heat n (t/4)))^2 * (((n:ℝ)+1)*heat n (t/2)) := by
      rw [← hq]
      ring
    _ ≤ _ := by
      have hp : 0 < heat n (t/4) := exp_pos _
      have hp' : 0 < heat n (t/2) := exp_pos _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)

theorem size_growth {x u v a K : ℝ} (hx : 0 < x) (hxu : x ≤ u) (huv : u ≤ v)
    (ha : 0 < a) (hb : a < 1) (hk : 0 < K)
    (hf : ∀ n : ℕ, -addPair n ≤ (K*(n:ℝ)^a)^2*((n:ℝ)+1)) :
    size v ^ 2 - size u ^ 2 ≤ (4*K*x^(-a)*scale (x/2))^2 := by
  have h := (size_sum ((hx.trans_le hxu).trans_le huv)).sub (size_sum (hx.trans_le hxu))
  have g := (heat_linear (half_pos hx)).mul_left ((4*K*x^(-a))^2)
  rw [mul_pow (4*K*x^(-a)),← h.tsum_eq,← g.tsum_eq]
  refine h.summable.tsum_le_tsum (fun n => ?_) g.summable
  change addPair n * heat n v - addPair n * heat n u ≤ _
  rw [show addPair n * heat n v - addPair n * heat n u =
        -addPair n * (heat n u - heat n v) by ring]
  refine le_trans ?_ (weight_total ha hb hx hk n)
  have hp : 0 ≤ heat n v := (exp_pos _).le
  exact mul_le_mul (hf n) ((sub_le_self _ hp).trans (heat_down hxu n))
    (sub_nonneg.mpr (heat_down huv n)) (by positivity)

end WaveGate

#print axioms WaveGate.size_pos
#print axioms WaveGate.size_sum
#print axioms WaveGate.heat_down
#print axioms WaveGate.weight_total
#print axioms WaveGate.size_growth
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem scale_bottom {v : ℝ} (hv : 0 < v) : 1 ≤ scale v*v := by
  rw [scale,inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith : -v < 0)))]
  linarith [Real.add_one_le_exp (-v)]

theorem scale_top {v : ℝ} (hv : 0 < v) (h : v ≤ 1) : scale v*v ≤ 2 := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (Real.exp_pos (-v)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  rw [scale,inv_mul_eq_div,div_le_iff₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith : -v < 0)))]
  have h1 : v+1 > 0 := by linarith
  apply le_of_mul_le_mul_right _ h1
  nlinarith

theorem lower_size {v : ℝ} (hv : 0 < v) : |F v| ≤ size v*v := by
  rw [size,mul_assoc]
  exact le_mul_of_one_le_right (abs_nonneg _) (scale_bottom hv)

theorem upper_size {v : ℝ} (hv : 0 < v) (h : v ≤ 1) : size v*v ≤ 2*|F v| := by
  rw [size,mul_assoc,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (scale_top hv h) (abs_nonneg _)

end WaveGate

#print axioms WaveGate.scale_bottom
#print axioms WaveGate.scale_top
#print axioms WaveGate.lower_size
#print axioms WaveGate.upper_size
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

def MinusPair (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
    -addPair n ≤ (K * (n:ℝ)^a)^2 * ((n:ℝ)+1)

theorem short_side {a K x t : ℝ} (ha : 1/2 < a) (hb : a < 1) (hk : 0 < K)
    (hf : ∀ n : ℕ, -addPair n ≤ (K*(n:ℝ)^a)^2*((n:ℝ)+1))
    (hx : 0 < x) (ht : t = width*x) (ht' : t ≤ 1) :
    size t ≤ (32*K + 3*mass a)*x^(-a)*(1/x) := by
  have ha' : 0 < a := by linarith
  have hxt : x ≤ t := by
    rw [ht]
    exact le_mul_of_one_le_left hx.le (by linarith [width_base])
  have hp := hx.trans_le hxt
  let B := 4*K*x^(-a)*scale (x/2)
  have hB : 0 < B := mul_pos (by positivity) (scale_pos (half_pos hx))
  have hm := mass_zero a
  rcases le_or_gt (size t) (2*B) with h|h
  · have hs : scale (x/2) ≤ 4/x := by
      rw [le_div_iff₀ hx]
      linarith [scale_top (half_pos hx) (by linarith)]
    calc
      _ ≤ 2*(4*K*x^(-a)*(4/x)) := h.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num))
      _ = (32*K)*x^(-a)*(1/x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith) (by positivity)) (by positivity)
  have hA : 0 < size t := by linarith
  have hl (v : ℝ) (h1 : x ≤ v) (h2 : v ≤ t) : size t * v/4 ≤ |F v| := by
    have hv := hx.trans_le h1
    have hh : size t ^ 2 - size v ^ 2 ≤ B^2 := size_growth hx h1 h2 ha' hb hk hf
    have hu : size t ≤ 2*size v := by
      nlinarith [size_pos hv]
    linarith [mul_le_mul_of_nonneg_right hu hv.le,upper_size hv (h2.trans ht')]
  have hu (v : ℝ) (h1 : t ≤ v) : |F v| ≤ 2 * size t * v := by
    have hv := hp.trans_le h1
    have hh : size v ^ 2 - size t ^ 2 ≤ B^2 := size_growth hx hxt h1 ha' hb hk hf
    have hg : size v ≤ 2*size t := by nlinarith [size_pos hv]
    exact (lower_size hv).trans (mul_le_mul_of_nonneg_right hg hv.le)
  refine (cone_bound hx ht hA hl hu ha hb).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith) (by positivity)) (by positivity)

end WaveGate

#print axioms WaveGate.short_side
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem abs_of_minus {a K : ℝ} (ha : 1/2 < a) (hb : a < 1) (hk : 0 < K)
    (hf : ∀ n : ℕ, -addPair n ≤ (K*(n:ℝ)^a)^2*((n:ℝ)+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → |F t| ≤ C*t^(-a) := by
  have hm := mass_zero a
  have hw := width_pos
  let C := (32*K + 3*mass a)*width^a*width
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C+1,by positivity,fun t ht => ?_⟩
  rcases le_total t 1 with h|h
  · have he : t = width * (t/width) := by field_simp
    have hu := short_side ha hb hk hf (div_pos ht hw) he h
    calc
      _ ≤ size t*t := lower_size ht
      _ ≤ (32*K + 3*mass a)*(t/width)^(-a)*(1/(t/width))*t :=
        mul_le_mul_of_nonneg_right hu ht.le
      _ = C*t^(-a) := by
        unfold C
        rw [Real.div_rpow ht.le hw.le, Real.rpow_neg hw.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (F_envelope ht).trans ?_
    rw [one_div,← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : -1 ≤ -a)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))

theorem right_of_minus {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) (h : MinusPair b) :
    RightFree b := by
  intro s hs
  obtain ⟨a,ha,hq⟩ := exists_between (lt_min hs hb')
  have h1 := hq.trans_le (min_le_right _ _)
  have h2 := hq.trans_le (min_le_left _ _)
  obtain ⟨K,hK,hf⟩ := h a ha h1
  obtain ⟨C,hC,hg⟩ := abs_of_minus (hb.trans_lt ha) h1 hK hf
  have hv : VEstimate (1-a) := by
    apply V_of_one_sided (by linarith) (by linarith) hC
    intro t ht
    rw [show 1-a-1 = -a by ring]
    exact (le_abs_self _).trans (hg t ht)
  exact right_of_V (by linarith) (by linarith) hv s (by linarith)

end WaveGate

#print axioms WaveGate.abs_of_minus
#print axioms WaveGate.right_of_minus
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction PairGate MeasureTheory Set

namespace WaveGate

theorem minus_of_prefix {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => liouville n) b) : MinusPair b := by
  intro a ha _
  obtain ⟨K,hK,hf⟩ := h a ha
  have hp : 0 < a := by linarith
  refine ⟨K*(2:ℝ)^a,by positivity,fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl|hn
  · simp [addPair,partialL_zero,Real.zero_rpow hp.ne']
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he (i : ℕ) (hi : i ≤ n) : |partialL i| ≤ K*(2:ℝ)^a*(n:ℝ)^a := by
    rw [RawGate.partialL_range,mul_assoc,← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    have hi' : (i:ℝ) ≤ n := Nat.cast_le.mpr hi
    exact (hf i).trans (mul_le_mul_of_nonneg_left
       (Real.rpow_le_rpow (by positivity) (by linarith) hp.le) hK.le)
  rw [addPair,← sum_neg_distrib]
  calc
    _ ≤ ∑ _i ∈ range (n+1), (K*(2:ℝ)^a*(n:ℝ)^a)^2 := by
      refine sum_le_sum fun i hi => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_neg,abs_mul,sq]
      exact mul_le_mul (he i (Nat.le_of_lt_succ (mem_range.mp hi))) (he _ (Nat.sub_le _ _))
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_comm]

theorem right_iff_minus {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ MinusPair b :=
  ⟨fun h => minus_of_prefix hb (liouville_power hb hb' h),right_of_minus hb hb'⟩

theorem RH_iff_minus : RiemannHypothesis ↔ MinusPair (1/2) :=
  ⟨fun h => (right_iff_minus le_rfl (by norm_num)).mp (right_of_RH h),
    fun h => RH_of_right (right_of_minus le_rfl (by norm_num) h)⟩

theorem W_iff_minus : W ↔ MinusPair (1/2) := W_iff_RH.trans RH_iff_minus

#check MinusPair
#check W_iff_minus

end WaveGate

#print axioms WaveGate.minus_of_prefix
#print axioms WaveGate.right_iff_minus
#print axioms WaveGate.RH_iff_minus
#print axioms WaveGate.W_iff_minus
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate PairGate

namespace GridGate

def sweep (n : ℕ) := (D 2 n : ℝ)

theorem sweep_succ (n : ℕ) : sweep (n+1) = sweep n + partialL (n+1) := by
  have h : D 2 (n+1) = D 2 n + D 1 (n+1) := sum_range_succ _ _
  rw [sweep,sweep,partialL_D,h,Int.cast_add]

theorem sweep_sum (n : ℕ) : sweep n = ∑ i ∈ range (n+1), partialL i := by
  induction n with
  | zero => simp [sweep,D,partialL_zero]
  | succ n ih => rw [sweep_succ,ih,sum_range_succ (n := n+1)]

theorem sweep_heat {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => sweep n * heat n t) (F t * scale t ^ 2) := by
  have hs := partialL_heat ht
  have he := heat_cauchy (f := partialL) (g := fun _ => 1) hs.summable (heat_unit ht)
  rw [hs.tsum_eq] at he
  simpa only [one_mul,mul_one,sweep_sum,heat_total ht,pow_two,mul_assoc] using he

theorem sweep_weight {a t K : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (hK : 0 < K)
    (n : ℕ) (h : sweep n ≤ K*(n:ℝ)^a * ((n:ℝ)+1)) :
    sweep n * heat n t ≤ (4*K*t^(-a)) * (((n:ℝ)+1)*heat n (t/2)) := by
  have hq : heat n (t/2) * heat n (t/2) = heat n t := by
    simp only [heat,← Real.exp_add]
    congr 1
    ring
  have hb : K*((n:ℝ)^a * heat n (t/2)) ≤ 4*K*t^(-a) := by
    have hu := WaveGate.heat_down (show t/4 ≤ t/2 by linarith) n
    have hc := (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (Nat.cast_nonneg n) a)).trans
      (damp_power ha ha' ht n)
    simpa only [← mul_assoc,mul_comm K (4:ℝ)] using mul_le_mul_of_nonneg_left hc hK.le
  calc
    _ ≤ K*(n:ℝ)^a * ((n:ℝ)+1) * heat n t := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = K*((n:ℝ)^a * heat n (t/2)) * (((n:ℝ)+1)*heat n (t/2)) := by rw [← hq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity) (exp_pos _).le)

end GridGate

#print axioms GridGate.sweep_succ
#print axioms GridGate.sweep_sum
#print axioms GridGate.sweep_heat
#print axioms GridGate.sweep_weight
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate PairGate

namespace GridGate

theorem transform_of_sweep {a K : ℝ} (ha : 0 < a) (ha' : a < 1) (hK : 0 < K)
    (h : ∀ n : ℕ, sweep n ≤ K*(n:ℝ)^a*((n:ℝ)+1)) (t : ℝ) (ht : 0 < t) :
    F t ≤ 16*K*t^(-a) := by
  have h1 := sweep_heat ht
  have h2 := (heat_linear (half_pos ht)).mul_left (4*K*t^(-a))
  have h3 := h1.summable.tsum_le_tsum
      (fun n => sweep_weight ha ha' ht hK n (h n)) h2.summable
  rw [h1.tsum_eq,h2.tsum_eq] at h3
  apply le_of_mul_le_mul_right _ (pow_pos (scale_pos ht) 2)
  calc
    _ ≤ (4*K*t^(-a)) * scale (t/2)^2 := h3
    _ ≤ (4*K*t^(-a)) * (2 * scale t)^2 :=
       mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos (half_pos ht)).le
         (scale_double ht) 2) (by positivity)
    _ = _ := by ring

theorem right_of_sweep {a K : ℝ} (ha : 1/2 < a) (ha' : a < 1) (hK : 0 < K)
    (h : ∀ n : ℕ, sweep n ≤ K*(n:ℝ)^a * ((n:ℝ)+1)) : RightFree a := by
  have hv : VEstimate (1-a) := by
    apply V_of_one_sided (by linarith) (by linarith) (show 0 < 16*K by positivity)
    intro t ht
    rw [show 1-a-1 = -a by ring]
    exact transform_of_sweep (by linarith) ha' hK h t ht
  exact fun s hs => right_of_V (by linarith) (by linarith) hv s (by linarith)

def Sample (a d K : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, n ≤ N ∧ ((N-n:ℕ) : ℝ) ≤ K*(N:ℝ)^(1-d) ∧
                    sweep n ≤ K*(N:ℝ)^a * ((N:ℝ)+1)

def SparseSweep (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → a < 1 → ∃ d K : ℝ, 0 < d ∧ d < 1 ∧ 0 < K ∧ Sample a d K

theorem prefix_zero : PrefixPower (fun n => liouville n) 1 := by
  intro a ha
  refine ⟨1,one_pos,fun n => ?_⟩
  rw [← partialL_range,one_mul]
  exact (partialL_bound n).trans (by
    have hh := Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ (n:ℝ)+1) ha.le
    rw [Real.rpow_one] at hh
    linarith)

end GridGate

#print axioms GridGate.transform_of_sweep
#print axioms GridGate.right_of_sweep
#print axioms GridGate.prefix_zero
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate PairGate

namespace GridGate

theorem prefix_top {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hf : ∀ i : ℕ, |((∑ n ∈ range (i+1), liouville n : ℤ) : ℝ)| ≤ K*((i:ℝ)+1)^a)
    {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    partialL i ≤ K*(2:ℝ)^a*(N:ℝ)^a := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  refine (le_abs_self _).trans ?_
  rw [partialL_range,mul_assoc,← Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
  have hi' : (i:ℝ) ≤ N := Nat.cast_le.mpr hi
  exact (hf i).trans (mul_le_mul_of_nonneg_left
     (Real.rpow_le_rpow (by positivity) (by linarith) ha.le) hK.le)

theorem sweep_gap {N n : ℕ} (hle : n ≤ N) {M : ℝ} (hm : ∀ i : ℕ, i ≤ N → partialL i ≤ M) :
    sweep N - sweep n ≤ ((N-n:ℕ):ℝ) * M := by
  rw [sweep_sum,sweep_sum,← sum_Ico_eq_sub _ (Nat.succ_le_succ hle)]
  calc
    _ ≤ ∑ _i ∈ Ico (n+1) (N+1), M := sum_le_sum fun i hi =>
      hm i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
    _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_add_right]

theorem sparse_of_prefix {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => liouville n) b) : SparseSweep b := by
  intro a ha _
  obtain ⟨K,hK,hf⟩ := h a ha
  have ha' : 0 < a := by linarith
  refine ⟨1/2,K*(2:ℝ)^a,by norm_num,by norm_num,by positivity,fun N => ?_⟩
  refine ⟨N,le_rfl,by rw [Nat.sub_self,Nat.cast_zero]; positivity,?_⟩
  rcases eq_or_ne N 0 with rfl|hN
  · simp [sweep,D,Real.zero_rpow ha'.ne']
  rw [sweep_sum]
  calc
    _ ≤ ∑ _i ∈ range (N+1), K*(2:ℝ)^a*(N:ℝ)^a := sum_le_sum fun i hi =>
      prefix_top ha' hK hf (Nat.pos_of_ne_zero hN) (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_comm]

end GridGate

#print axioms GridGate.prefix_top
#print axioms GridGate.sweep_gap
#print axioms GridGate.sparse_of_prefix
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate PairGate

namespace GridGate

theorem sample_step {a d K b : ℝ} (ha : 1/2 < a) (ha' : a < 1)
    (hd : 0 < d) (hK : 0 < K) (hs : Sample a d K)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hp : PrefixPower (fun n => liouville n) b) :
    RightFree (max a (b-d/2)) := by
  let c := max a (b-d/2)
  let u := b+d/2
  obtain ⟨J,hJ,hf⟩ := hp u (by unfold u; linarith)
  have hu : 0 < u := by unfold u; linarith
  have hca : a ≤ c := le_max_left _ _
  have hcb : b-d/2 ≤ c := le_max_right _ _
  have hc' : c < 1 := max_lt ha' (by linarith)
  apply right_of_sweep (ha.trans_le hca) hc'
    (show 0 < K+K*(J*(2:ℝ)^u) by positivity)
  intro N
  rcases eq_or_ne N 0 with rfl|hN
  · simp [sweep,D,Real.zero_rpow (show 0 < c by linarith).ne']
  have hN' := Nat.pos_of_ne_zero hN
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hx' : 0 < (N:ℝ) := by linarith
  obtain ⟨n,hn,hgap,hsum⟩ := hs N
  let M := J*(2:ℝ)^u
  have hm : 0 < M := by unfold M; positivity
  have ht : sweep N - sweep n ≤ K*M*(N:ℝ)^c*((N:ℝ)+1) := by
    calc
      _ ≤ ((N-n:ℕ):ℝ)*(M*(N:ℝ)^u) :=
        sweep_gap hn (fun i hi => prefix_top hu hJ hf hN' hi)
      _ ≤ K*(N:ℝ)^(1-d)*(M*(N:ℝ)^u) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = K*M*(N:ℝ)^((1-d)+u) := by rw [Real.rpow_add hx' (1-d) u]; ring
      _ ≤ K*M*(N:ℝ)^(c+1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by unfold u; linarith)) (by positivity)
      _ = K*M*(N:ℝ)^c*N := by rw [Real.rpow_add hx',Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hn' : sweep n ≤ K*(N:ℝ)^c*((N:ℝ)+1) := hsum.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx hca) hK.le) (by positivity))
  change sweep N ≤ (K+K*M)*(N:ℝ)^c*((N:ℝ)+1)
  linarith only [ht,hn']

end GridGate

#print axioms GridGate.sample_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Real Finset Filter ArithmeticFunction RawGate PairGate

namespace GridGate

theorem right_of_sample {a d K : ℝ} (ha : 1/2 < a) (ha' : a < 1)
    (hd : 0 < d) (hK : 0 < K) (hs : Sample a d K) : RightFree a := by
  have step (b : ℝ) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
      (hp : PrefixPower (fun n => liouville n) b) :
      RightFree (max a (b-d/2)) := sample_step ha ha' hd hK hs hb hb' hp
  have boot (n : ℕ) : PrefixPower (fun k => liouville k) (max a (1-(n:ℝ)*(d/2))) := by
    induction n with
    | zero => simpa [max_eq_right ha'.le] using prefix_zero
    | succ n ih =>
      let b := max a (1-(n:ℝ)*(d/2))
      have hb : 1/2 ≤ b := ha.le.trans (le_max_left _ _)
      have hb' : b ≤ 1 := max_le ha'.le (sub_le_self _ (by positivity))
      have he : max a (1-((n+1:ℕ):ℝ)*(d/2)) = max a (b-d/2) := by
        rw [Nat.cast_add,Nat.cast_one]
        unfold b
        rcases le_total a (1-(n:ℝ)*(d/2)) with h|h
        · rw [max_eq_right h]
          congr 1
          ring
        · rw [max_eq_left h,max_eq_left (show 1-((n:ℝ)+1)*(d/2) ≤ a by linarith),
            max_eq_left (show a-d/2 ≤ a by linarith)]
      rw [he]
      exact liouville_power (ha.le.trans (le_max_left _ _)) (max_lt ha' (by linarith))
        (step b hb hb' ih)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-a)/(d/2))
  have hl := (div_lt_iff₀ (by linarith : 0 < d/2)).mp hn
  have h := boot n
  rw [max_eq_left (show 1-(n:ℝ)*(d/2) ≤ a by linarith)] at h
  have hh := step a ha.le ha'.le h
  rwa [max_eq_left (show a-d/2 ≤ a by linarith)] at hh

theorem right_of_sparse {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1)
    (hs : SparseSweep b) : RightFree b := by
  intro s h
  obtain ⟨a,ha,hq⟩ := exists_between (lt_min h hb')
  have h1 := hq.trans_le (min_le_right _ _)
  have h2 := hq.trans_le (min_le_left _ _)
  obtain ⟨d,K,hd,_,hK,hf⟩ := hs a ha h1
  exact right_of_sample (hb.trans_lt ha) h1 hd hK hf s h2

theorem right_iff_sparse {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ SparseSweep b :=
  ⟨fun h => sparse_of_prefix hb (liouville_power hb hb' h),right_of_sparse hb hb'⟩

theorem RH_iff_sparse : RiemannHypothesis ↔ SparseSweep (1/2) :=
  ⟨fun h => (right_iff_sparse le_rfl (by norm_num)).mp (right_of_RH h),
    fun h => RH_of_right (right_of_sparse le_rfl (by norm_num) h)⟩

theorem W_iff_sparse : W ↔ SparseSweep (1/2) := W_iff_RH.trans RH_iff_sparse

#check Sample
#check SparseSweep
#check right_of_sample
#check W_iff_sparse

end GridGate

#print axioms GridGate.right_of_sample
#print axioms GridGate.right_of_sparse
#print axioms GridGate.right_iff_sparse
#print axioms GridGate.RH_iff_sparse
#print axioms GridGate.W_iff_sparse
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem log_disk {R A : ℝ} (hR : 0 < R) (hA : 1 ≤ A) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ Real.exp A * ‖f 0‖) :
    ‖logDeriv f 0‖ ≤ (Real.exp 1+1) * (4*A) / R := by
  have h0 : (0:ℂ) ∈ ball 0 R := mem_ball_self hR
  have hp (w) (hw : w ∈ ball (0:ℂ) R) : 0 < ‖f w‖ := norm_pos_iff.mpr (hn w hw)
  have hh : InnerProductSpace.HarmonicOnNhd (fun w => Real.log ‖f w‖) (ball (0:ℂ) R) :=
    fun w hw => (hd.analyticOnNhd isOpen_ball w hw).harmonicAt_log_norm (hn w hw)
  obtain ⟨F, hF, he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have he' (w) (hw : w ∈ ball (0:ℂ) R) : (F w).re = Real.log ‖f w‖ := he hw
  let g (w : ℂ) := F w - F 0
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    hF.differentiableOn.sub (differentiableOn_const _)
  have hA' : 0 < A := by linarith
  have hm : MapsTo g (ball (0:ℂ) R) {z | z.re ≤ A} := by
    intro w hw
    have hw' := Real.log_le_log (hp w hw) (hb w hw)
    rw [Real.log_mul (Real.exp_pos _).ne' (hp 0 h0).ne',Real.log_exp] at hw'
    change (F w - F 0).re ≤ A
    rw [sub_re, he' w hw, he' 0 h0]
    linarith
  let r := R/(4*A)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := div_le_self hR.le (by linarith)
  have hs : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball hr'
  have ht : MapsTo f (ball (0:ℂ) r) (closedBall (f 0) ((Real.exp 1+1)*‖f 0‖)) := by
    intro z hz
    have hzr := (lt_div_iff₀ (show 0 < 4*A by positivity)).mp
      (show ‖z‖ < R/(4*A) from mem_ball_zero_iff.mp hz)
    have hzR := mem_ball_zero_iff.mp (hs hz)
    have hh' : ‖g z‖ ≤ 1 := by
      apply (borelCaratheodory_zero hA' hg hm hR (hs hz) (sub_self _)).trans
      rw [div_le_iff₀ (sub_pos.mpr hzR)]
      nlinarith [mul_le_mul_of_nonneg_right hA (norm_nonneg z)]
    have ht := (Complex.abs_re_le_norm (g z)).trans hh'
    have hu := (abs_le.mp ht).2
    unfold g at hu
    rw [sub_re,he' z (hs hz), he' 0 h0] at hu
    have hc : ‖f z‖ ≤ Real.exp 1 * ‖f 0‖ := by
      rw [← Real.log_le_log_iff (hp z (hs hz)) (mul_pos (Real.exp_pos _) (hp 0 h0)),
          Real.log_mul (Real.exp_pos _).ne' (hp 0 h0).ne', Real.log_exp]
      linarith
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hu := Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono hs) ht hr
  rw [logDeriv_apply,norm_div,div_le_iff₀ (hp 0 h0)]
  exact hu.trans (le_of_eq (by unfold r; field_simp))

end PsiGate

#print axioms PsiGate.log_disk
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem log_adjust {A T e : ℝ} {k : ℕ} (ha : 0 < A) (ht : 1 ≤ T) (he : 0 < e) :
    A*T^k ≤ Real.exp ((1 + A + k/e)*T^e) := by
  have hp := zero_lt_one.trans_le ht
  have h := Real.log_le_rpow_div hp.le he
  have h1 : 1 ≤ T^e := Real.one_le_rpow ht he.le
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_mul ha.ne'
    (by positivity), Real.log_pow,Real.log_exp]
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  rw [show (k:ℝ)*(T^e/e)=k/e*T^e by ring] at h2
  nlinarith [Real.log_le_sub_one_of_pos ha]

theorem local_log_growth {b σ e : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ ≤ 3/2) (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
                   ‖logDeriv regularZeta s‖ ≤ D * stripBase s.im ^ e := by
  obtain ⟨C,hC,k,hk⟩ := regularZeta_inv_strip hb hr hl (by linarith)
  let R := (σ-b)/4
  have hR : 0 < R := by unfold R; linarith
  have hR' : R < 1/2 := by unfold R; linarith
  let A := 100 * dirMajor 2 * C
  let P := 1 + A + ((2+k:ℕ):ℝ)/e
  have hc := dirMajor_pos 2
  have hA : 0 < A := by unfold A; positivity
  have hP : 1 ≤ P := le_add_of_le_of_nonneg (le_add_of_nonneg_right hA.le) (by positivity)
  have hp := zero_lt_one.trans_le hP
  refine ⟨(Real.exp 1+1)*(4*P)/R,by positivity,?_⟩
  intro s hs hs'
  let f := fun z => regularZeta (s+z)
  let T := stripBase s.im
  have ht : 1 ≤ T := stripBase_one _
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hl' (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : b < (s+z).re := by
    have h := mem_ball_zero_iff.mp hz
    rw [add_re]
    unfold R at h
    linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have hd : DifferentiableOn ℂ f (ball 0 R) := fun z hz =>
    ((regularZeta_diff (ne_zero_of_re_pos (by linarith [hl' z hz] : 0 < (s+z).re))).comp z
      (differentiableAt_const s |>.add differentiableAt_id)).differentiableWithinAt
  have hn (z) (hz : z ∈ ball (0:ℂ) R) : f z ≠ 0 :=
    regularZeta_free (by linarith : 0 ≤ b) hr (hl' z hz)
  have hf : ‖f 0‖ = ‖regularZeta s‖ := by simp [f]
  have h0 : 0 < ‖regularZeta s‖ := norm_pos_iff.mpr
    (regularZeta_free (by linarith : 0 ≤ b) hr (hl.trans_le hs))
  have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
      ‖f z‖ ≤ Real.exp (P*T^e) * ‖f 0‖ := by
    let w : ℂ := ⟨2,s.im⟩
    have hw : w.re = 2 := rfl
    have hw' : ‖s-w‖ ≤ 3/2 := by
      have he' : s-w = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [w]
      rw [he',norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
      linarith
    have hu' : ‖s-w+z‖ < 2 := by
      have ht' := mem_ball_zero_iff.mp hz
      linarith [norm_add_le (s-w) z]
    have hEq : w+(s-w+z)=s+z := by ring
    have hi := zeta_disk_upper hw hu' (by rw [hEq]; exact hb.trans (hl' z hz).le)
    rw [hEq] at hi
    have hg : ‖f z‖ ≤ (100*dirMajor 2) * T^2 := hi
    rw [hf,← div_le_iff₀ h0,div_eq_mul_inv,← norm_inv]
    calc
      _ ≤ ((100*dirMajor 2)*T^2)*(C*T^k) :=
        mul_le_mul hg (hk s hs hs') (norm_nonneg _) (by positivity)
      _ = A*T^(2+k:ℕ) := by unfold A; rw [pow_add]; ring
      _ ≤ _ := log_adjust hA ht he
  have hv := log_disk hR (one_le_mul_of_one_le_of_one_le hP (Real.one_le_rpow ht he.le)) hd hn hm
  have hder : HasDerivAt f (deriv regularZeta s) 0 := by
    have hs0 := regularZeta_diff (ne_zero_of_re_pos (by linarith : 0 < s.re))
    have hg : HasDerivAt regularZeta (deriv regularZeta s) (s+0) := by simpa using hs0.hasDerivAt
    simpa [f,Function.comp_def] using hg.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add s)
  rw [logDeriv_apply, hder.deriv, show f 0 = regularZeta s by simp [f]] at hv
  refine hv.trans_eq ?_
  change (Real.exp 1+1)*(4*(P*T^e))/R = (Real.exp 1+1)*(4*P)/R*T^e
  ring

end PsiGate

#print axioms PsiGate.log_adjust
#print axioms PsiGate.local_log_growth
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem marks_cv {s : ℂ} (hs : 1 < s.re) : MellinConvergent marks s := by
  let m := volume.restrict (Ioi (0:ℝ))
  let f := fun (n : ℕ) (t : ℝ) => (t:ℂ)^(s-1) • mark n t
  have hf (n) : Integrable (f n) m := (mark_mellin n hs).1
  have ha : Summable (fun n => ∫ t, ‖f n t‖ ∂m) := mark_norm_sum hs
  have hc : ContinuousOn (fun t : ℝ => (t:ℂ)^(s-1) • marks t) (Ioi 0) := by
    intro t ht
    have hp : (t:ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; exact Or.inl ht
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const hp).continuousWithinAt.smul
      (marks_cont t ht)
  refine ⟨hc.aestronglyMeasurable measurableSet_Ioi,?_⟩
  have h (i : ℕ) : ∫⁻ t, ‖f i t‖ₑ ∂m = ‖∫ t, ‖f i t‖ ∂m‖ₑ := by
    rw [← ofReal_norm (∫ t, ‖f i t‖ ∂m),
      Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (f i t))),
      ofReal_integral_norm_eq_lintegral_enorm (hf i)]
  refine lt_of_le_of_lt (b := ∫⁻ t, ∑' n, ‖f n t‖ₑ ∂m) ?_ ?_
  · refine lintegral_mono fun t => ?_
    change ‖(t:ℂ)^(s-1) • marks t‖ₑ ≤ _
    rw [marks,smul_eq_mul,← tsum_mul_left]
    exact enorm_tsum_le_tsum_enorm
  · rw [lintegral_tsum (fun n => (hf n).1.enorm), funext h,lt_top_iff_ne_top]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 ha.abs

def density (s : ℂ) : ℂ := 1/2 + logDeriv regularZeta s

theorem density_diff {s : ℂ} (hs : 0 < s.re) (hn : regularZeta s ≠ 0) :
    DifferentiableAt ℂ density s := by
  have h : AnalyticAt ℂ regularZeta s := by
    have hg : DifferentiableOn ℂ regularZeta {z | 0 < z.re} :=
      fun z hz => (regularZeta_diff (ne_zero_of_re_pos hz)).differentiableWithinAt
    exact hg.analyticOnNhd (isOpen_lt continuous_const continuous_re) s hs
  have hl : DifferentiableAt ℂ (logDeriv regularZeta) s :=
    h.deriv.differentiableAt.div h.differentiableAt hn
  exact hl.const_add _

theorem density_eq {s : ℂ} (hs : 1 < s.re) :
    density s = 1/2 + (1/(s-1)+deriv riemannZeta s/riemannZeta s) := by
  have hh := regularZeta_diff (ne_zero_of_one_lt_re hs)
  have hd : HasDerivAt mirror (deriv regularZeta s * (-1)) (-s) := by
    exact ((show HasDerivAt regularZeta (deriv regularZeta s) (-(-s)) by
      rw [neg_neg]; exact hh.hasDerivAt).comp (-s) (hasDerivAt_id' (-s)).neg)
  have ht := mirror_log hs
  rw [logDeriv_apply,hd.deriv,mirror,neg_neg,mul_neg_one,neg_div,neg_inj] at ht
  rw [density,logDeriv_apply,ht]

end PsiGate

#print axioms PsiGate.marks_cv
#print axioms PsiGate.density_diff
#print axioms PsiGate.density_eq
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

def fixedCost := ‖(1/2:ℂ)‖ + (1 + ∑' n, ‖LSeries.term (fun k => (vonMangoldt k : ℂ)) (2:ℂ) n‖)

theorem density_two {z : ℂ} (hz : z.re = 2) : ‖density z‖ ≤ fixedCost := by
  have h : 1 < z.re := by linarith
  let f := fun n => (vonMangoldt n : ℂ)
  have hf : Summable (LSeries.term f (2:ℂ)) := LSeriesSummable_vonMangoldt (by norm_num)
  have hg : Summable (LSeries.term f z) := LSeriesSummable_vonMangoldt h
  have ht : ‖deriv riemannZeta z/riemannZeta z‖ ≤ ∑' n, ‖LSeries.term f (2:ℂ) n‖ := by
    rw [← norm_neg,← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
    exact (norm_tsum_le_tsum_norm hg.norm).trans <| hg.norm.tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re f (show (2:ℂ).re ≤ z.re by rw [hz]; norm_num)) hf.norm
  have h₁ : ‖1/(z-1)‖ ≤ 1 := by
    rw [norm_div,norm_one]
    apply div_le_self zero_le_one
    have h₂ := re_le_norm (z-1)
    rw [sub_re,one_re,hz] at h₂
    linarith
  rw [density_eq h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_add_le _ _).trans (add_le_add h₁ ht)))

theorem density_two_diff (z : ℂ) (hz : z.re = 2) : DifferentiableAt ℂ density z := by
  have hh : 1 < z.re := by linarith
  apply density_diff (by linarith)
  have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
  rw [regularZeta_eq (ne_zero_of_one_lt_re hh) h1]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hh.le)

theorem deficit_pair {s : ℂ} (hs : 1 < s.re) :
    HasMellin (deficit 0 0) s (smoothK 1 s * density s) := by
  have h := ceiling_mellin hs (le_of_lt zero_lt_one) 0
  have hm := hasMellin_sub h.1 (marks_cv hs)
  refine ⟨hm.1,hm.2.trans ?_⟩
  rw [h.2, marks_mellin hs, density_eq hs, smooth_one,ofReal_zero,zero_mul,zero_add]
  have h0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  have h1 : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have h2 : s+1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re,one_re]; linarith)
  field_simp
  ring

end PsiGate

#print axioms PsiGate.density_two
#print axioms PsiGate.density_two_diff
#print axioms PsiGate.deficit_pair
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem deficit_cont {x : ℝ} (hx : 0 < x) : ContinuousAt (deficit 0 0) x := by
  have h := (back_cont 0 0).continuousAt (Ioi_mem_nhds (inv_pos.mpr hx))
  have h' : ContinuousAt (fun t : ℝ => t⁻¹) x := continuousAt_id.inv₀ hx.ne'
  simpa [back,Function.comp_def] using h.comp h'

theorem deficit_inv {x : ℝ} (hx : 0 < x) :
    deficit 0 0 x⁻¹ = (1 / (2 * Real.pi) : ℝ) •
       (∫ t : ℝ, ordIntegrand density 1 x (line 2 t)) := by
  have he (t : ℝ) : mellin (deficit 0 0) (line 2 t) =
      smoothK 1 (line 2 t) * density (line 2 t) :=
    (deficit_pair (by rw [line_re]; norm_num : 1 < (line 2 t).re)).2
  have hv : VerticalIntegrable (mellin (deficit 0 0)) 2 := by
    change Integrable (fun t : ℝ => mellin (deficit 0 0) (line 2 t))
    simp_rw [he]
    simpa only [ordIntegrand, ofReal_one, one_cpow, one_mul] using
      ord_int_line density_two_diff (fun z hz => density_two hz) (by norm_num : (0:ℝ) < 1)
  have h := mellinInv_mellin_eq 2 (deficit 0 0) (inv_pos.mpr hx)
    (deficit_pair (by norm_num : 1 < ((2:ℝ):ℂ).re)).1 hv (deficit_cont (inv_pos.mpr hx))
  change (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ((x⁻¹:ℝ):ℂ) ^ (-line 2 t) •
    mellin (deficit 0 0) (line 2 t)) = _ at h
  rw [← h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul,he,ordIntegrand,cpow_neg,ofReal_inv,inv_cpow_ofReal_nonneg hx.le, inv_inv]

def err (N : ℕ) := (N:ℝ)*((N:ℝ)-1)/2 - bill N

theorem err_eq {N : ℕ} (hn : 0 < N) :
    (err N : ℂ) = (N:ℂ)*deficit 0 0 (N:ℝ)⁻¹ := by
  have hx : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [deficit,ceiling_inv hx,bill_eq hn,max_eq_left (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))]
  unfold err
  push_cast
  have hn' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

end PsiGate

#print axioms PsiGate.deficit_cont
#print axioms PsiGate.deficit_inv
#print axioms PsiGate.err_eq
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

def total (N : ℕ) := ∑ n ∈ Finset.range (N+1), vonMangoldt n

theorem err_step (N : ℕ) : err (N+1) - err N = N - total N := by
  have hb : bill (N+1) - bill N = total N := by
    have hz : bill N = ∑ n ∈ Finset.range (N+1), ((N:ℝ)-n) * vonMangoldt n := by
      rw [Finset.sum_range_succ]
      simp [bill]
    rw [hz,bill,total,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [err,err,Nat.cast_succ]
  linarith

theorem total_integral {N : ℕ} (hn : 0 < N) :
    (↑((N:ℝ)-total N):ℂ) =
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ordStep density N (line 2 t)) := by
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hy : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hi := ord_int_line density_two_diff (fun z hz => density_two hz) hx
  have hj := ord_int_line density_two_diff (fun z hz => density_two hz) hy
  have he' (s : ℂ) : ordStep density N s =
      (↑((N:ℝ)+1) : ℂ)*ordIntegrand density 1 ((N:ℝ)+1) s -
      (↑(N:ℝ) : ℂ)*ordIntegrand density 1 N s := by
    rw [ordStep, powerStep, cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'),
      cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one, cpow_one]
    unfold ordIntegrand
    ring
  rw [← err_step,ofReal_sub,err_eq (Nat.succ_pos N),err_eq hn, Nat.cast_succ (R := ℝ),
    deficit_inv hy,deficit_inv hx]
  simp_rw [he']
  rw [integral_sub (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  simp only [real_smul,ofReal_add,ofReal_natCast,ofReal_one,Nat.cast_succ]
  ring

end PsiGate

#print axioms PsiGate.err_step
#print axioms PsiGate.total_integral
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem density_growth {b σ e : ℝ} (hb : 1/2 ≤ b) (hr : RightFree b)
    (hl : b < σ) (hu : σ ≤ 3/2) (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
                   ‖density s‖ ≤ D * stripBase s.im ^ e := by
  obtain ⟨D,hD,hg⟩ := local_log_growth hb hr hl hu he
  refine ⟨‖(1/2:ℂ)‖+D,by positivity,fun s hs ht => ?_⟩
  rw [density,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_rpow (stripBase_one _) he.le)) (hg s hs ht))

def Power (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, |(N:ℝ)-total N| ≤ K*((N:ℝ)+1)^a

theorem power {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) (hr : RightFree b) :
    Power b := by
  intro a ha
  obtain ⟨p,hbp,hp⟩ := exists_between (lt_min ha hb')
  have hpa := hp.trans_le (min_le_left _ _)
  have hpu := hp.trans_le (min_le_right _ _)
  let σ := (b+p)/2
  let e := (p-b)/4
  have hs : b < σ := by unfold σ; linarith
  have hu : σ < 1 := by unfold σ; linarith
  have hε : 0 < e := by unfold e; linarith
  have hε' : 2*e ≤ 1 := by unfold e; linarith
  obtain ⟨D,hD,hg'⟩ := density_growth hb hr hs (by linarith) hε
  let A := ‖(1 / (2 * Real.pi) : ℝ)‖ * 3 * (smoothC 1 * D) *
    (∫ t : ℝ, stripBase t ^ (-(1+e)))
  refine ⟨|A|+1, by positivity, ?_⟩
  intro N
  rcases eq_or_ne N 0 with rfl|hne
  · rw [show total 0 = 0 by simp [total],Nat.cast_zero,zero_add,sub_zero,abs_zero,Real.one_rpow]
    positivity
  have hn := Nat.pos_of_ne_zero hne
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hi := ordStep_shift (hb.trans hs.le) (by linarith) hD hε hε'
    (fun z hl _ => density_diff (by linarith : 0 < z.re)
      (regularZeta_free (by linarith : 0 ≤ b) hr (hs.trans_le hl))) hg' hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, total_integral hn, norm_smul]
  calc
    _ ≤ ‖(1 / (2 * Real.pi) : ℝ)‖ *
        (3 * ((N:ℝ)+1)^(σ+2*e) * (smoothC 1 * D) * ∫ t : ℝ, stripBase t ^ (-(1+e))) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = A * ((N:ℝ)+1)^p := by rw [show σ+2*e = p by unfold σ e; ring]; unfold A; ring
    _ ≤ (|A|+1) * ((N:ℝ)+1)^p := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith) hpa.le) (by positivity)

end PsiGate

#print axioms PsiGate.density_growth
#print axioms PsiGate.power
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem total_nonneg (n : ℕ) : 0 ≤ total n :=
  Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem total_top (N : ℕ) :
    total N ≤ ((N:ℝ)+1) * Real.log ((N:ℝ)+1) := by
  calc
    _ ≤ ∑ _n ∈ Finset.range (N+1), Real.log ((N:ℝ)+1) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rcases eq_or_ne n 0 with rfl|h
      · simpa using Real.log_nonneg (show 1 ≤ (N:ℝ)+1 by simp)
      exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
        (by exact_mod_cast (Finset.mem_range.mp hn).le))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]

theorem power_start : Power 1 := by
  intro a ha
  have h : 0 < a-1 := by linarith
  refine ⟨1+1/(a-1),by positivity,fun N => ?_⟩
  let X := (N:ℝ)+1
  have hx : 1 ≤ X := by unfold X; simp
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have hn : (N:ℝ) ≤ X^a := by
    refine le_trans (b := X) (by unfold X; linarith) ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx ha.le
  have ht : total N ≤ (1/(a-1))*X^a := by
    refine (total_top N).trans ?_
    calc
      X * Real.log X ≤ X * (X^(a-1)/(a-1)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx'.le h) hx'.le
      _ = _ := by rw [Real.rpow_sub hx',Real.rpow_one]; field_simp
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg N),abs_of_nonneg (total_nonneg _)]
  change (N:ℝ)+total N ≤ (1+1/(a-1))*X^a
  linarith

end PsiGate

#print axioms PsiGate.total_nonneg
#print axioms PsiGate.total_top
#print axioms PsiGate.power_start
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

def Good (n : ℕ) : Prop := oddProduct n * side 0 n ≤ side 1 n

def Cover : Prop :=
  ∃ k C : ℕ, 0 < k ∧ 0 < C ∧ ∀ N : ℕ, ∃ n : ℕ, n ≤ N ∧
    (N-n)^(k+1) ≤ C^(k+1)*N^k ∧ Good n

def Net (d K : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, n ≤ N ∧ ((N-n:ℕ):ℝ) ≤ K*(N:ℝ)^(1-d) ∧ Good n

theorem net_of_cover (h : Cover) : ∃ d K : ℝ, 0 < d ∧ d < 1 ∧ 0 < K ∧ Net d K := by
  obtain ⟨k,C,hk,hC,hg⟩ := h
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hq : 1 < (↑(k+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith
  let d := 1/(↑(k+1:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := by
    unfold d
    rw [div_lt_iff₀ (by linarith : 0 < ((k+1:ℕ):ℝ))]
    linarith
  refine ⟨d,C,hd,hd',Nat.cast_pos.mpr hC,fun N => ?_⟩
  obtain ⟨n,hn,ht,hs⟩ := hg N
  refine ⟨n,hn,?_,hs⟩
  have he : (1-d)*(↑(k+1:ℕ):ℝ) = k := by
    unfold d
    rw [Nat.cast_succ]
    field_simp
    ring
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.succ_ne_zero k)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N), he,Real.rpow_natCast]
  exact_mod_cast ht

theorem good_cap {n : ℕ} (hg : Good n) :
    Real.log (oddProduct n) ≤ (n:ℝ)^2/2 := by
  have h0 : 0 < (oddProduct n : ℝ) := by exact_mod_cast product_pos n
  have h1 : 0 < (side 0 n : ℝ) := by exact_mod_cast side_pos 0 n
  have h2 : (oddProduct n : ℝ) * side 0 n ≤ side 1 n := by
    unfold Good at hg
    exact_mod_cast hg
  have h := Real.log_le_log (mul_pos h0 h1) h2
  rw [Real.log_mul h0.ne' h1.ne'] at h
  linarith [side_cost n]

theorem good_error {n : ℕ} (hg : Good n) {a : ℝ} (ha : 1/2 < a) :
    -err n ≤ (2/(a-1/2)+1)*(n:ℝ)*(n:ℝ)^a := by
  by_cases hn : 2 ≤ n
  · have h1 := (cost_squares n).trans (sqrt_cost hn ha)
    have h2 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h3 := mul_le_mul_of_nonneg_left (Real.one_le_rpow h2 (by linarith : 0 ≤ a))
      (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    unfold err
    linarith [good_cap hg]
  have hp : 0 < a-1/2 := by linarith
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl|rfl
  · simp [err,bill]
  · have he : err 1 = 0 := by
      unfold err bill
      rw [show (1:ℕ) = 0+1 from rfl,Finset.sum_range_succ]
      simp
    rw [he,neg_zero]
    positivity

end PsiGate

#print axioms PsiGate.net_of_cover
#print axioms PsiGate.good_cap
#print axioms PsiGate.good_error
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem err_gap {n N : ℕ} (hn : n ≤ N) {M : ℝ}
    (ht : ∀ i : ℕ, i < N → |(i:ℝ)-total i| ≤ M) :
    err n - err N ≤ ((N-n:ℕ):ℝ) * M := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hp := ih fun i hi => ht i (by omega)
    have hm := (abs_le.mp (ht N (by omega))).1
    rw [Nat.succ_sub hN,Nat.cast_succ]
    linarith [err_step N]

theorem err_prefix {a d K b u J : ℝ} (ha : 1/2 < a)
    (_hd : 0 < d) (hk : 0 < K) (hs : Net d K)
    (hb : a ≤ b) (hu : 0 ≤ u) (hu' : u ≤ b+d) (hj : 0 < J)
    (hf : ∀ n : ℕ, |(n:ℝ)-total n| ≤ J*((n:ℝ)+1)^u) :
    BillBound b (2/(a-1/2)+1+K*J) := by
  intro N hN
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : 0 < (N:ℝ) := by linarith
  have ha' : 0 < a-1/2 := by linarith
  let A := 2/(a-1/2)+1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨n,hn,hgap,hg⟩ := hs N
  have h1 : -err n ≤ A*(N:ℝ)*(N:ℝ)^b := by
    refine (good_error hg ha).trans ?_
    have hh : (n:ℝ) ≤ N := Nat.cast_le.mpr hn
    exact mul_le_mul (mul_le_mul_of_nonneg_left hh hA.le)
      ((Real.rpow_le_rpow (Nat.cast_nonneg n) hh (by linarith : 0 ≤ a)).trans
        (Real.rpow_le_rpow_of_exponent_le hN' hb)) (by positivity) (by positivity)
  have ht (i : ℕ) (hi : i < N) : |(i:ℝ)-total i| ≤ J*(N:ℝ)^u :=
    (hf i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) hu) hj.le)
  have h2 : err n - err N ≤ K*J*(N:ℝ)*(N:ℝ)^b := by
    calc
      _ ≤ ((N-n:ℕ):ℝ)*(J*(N:ℝ)^u) := err_gap hn ht
      _ ≤ K*(N:ℝ)^(1-d)*(J*(N:ℝ)^u) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = K*J*(N:ℝ)^((1-d)+u) := by rw [Real.rpow_add hx (1-d) u]; ring
      _ ≤ K*J*(N:ℝ)^(1+b) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN' (by linarith)) (by positivity)
      _ = _ := by rw [Real.rpow_add hx 1 b,Real.rpow_one]; ring
  unfold err at h1 h2
  change bill N ≤ (N:ℝ)^2/2 + (A+K*J)*N*(N:ℝ)^b
  linarith

end PsiGate

#print axioms PsiGate.err_gap
#print axioms PsiGate.err_prefix
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

theorem net_step {a d K b : ℝ} (ha : 1/2 < a) (ha' : a < 1)
    (hd : 0 < d) (hK : 0 < K) (hs : Net d K) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hp : Power b) : RightFree (max a (b-d/2)) := by
  obtain ⟨J,hj,hf⟩ := hp (b+d/2) (by linarith)
  have hca : a ≤ max a (b-d/2) := le_max_left _ _
  have hcb : b-d/2 ≤ max a (b-d/2) := le_max_right _ _
  have ha0 : 0 < a-1/2 := by linarith
  exact right_of_bill (ha.le.trans hca) (max_le ha'.le (by linarith))
    (by positivity : 0 ≤ 2/(a-1/2)+1+K*J)
    (err_prefix ha hd hK hs hca (by linarith : 0 ≤ b+d/2) (by linarith) hj hf)

theorem right_of_net {a d K : ℝ} (ha : 1/2 < a) (ha' : a < 1)
    (hd : 0 < d) (hK : 0 < K) (hs : Net d K) : RightFree a := by
  have step (b : ℝ) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
      (hp : Power b) :
      RightFree (max a (b-d/2)) := net_step ha ha' hd hK hs hb hb' hp
  have boot (n : ℕ) : Power (max a (1-(n:ℝ)*(d/2))) := by
    induction n with
    | zero => simpa [max_eq_right ha'.le] using power_start
    | succ n ih =>
      let b := max a (1-(n:ℝ)*(d/2))
      have hb : 1/2 ≤ b := ha.le.trans (le_max_left _ _)
      have hb' : b ≤ 1 := max_le ha'.le (sub_le_self _ (by positivity))
      have he : max a (1-((n+1:ℕ):ℝ)*(d/2)) = max a (b-d/2) := by
        rw [Nat.cast_add,Nat.cast_one]
        unfold b
        rcases le_total a (1-(n:ℝ)*(d/2)) with h|h
        · rw [max_eq_right h]
          congr 1
          ring
        · rw [max_eq_left h,max_eq_left (show 1-((n:ℝ)+1)*(d/2) ≤ a by linarith),
            max_eq_left (show a-d/2 ≤ a by linarith)]
      rw [he]
      exact power (ha.le.trans (le_max_left _ _)) (max_lt ha' (by linarith))
        (step b hb hb' ih)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-a)/(d/2))
  have hl := (div_lt_iff₀ (by linarith : 0 < d/2)).mp hn
  have h := boot n
  rw [max_eq_left (show 1-(n:ℝ)*(d/2) ≤ a by linarith)] at h
  have hh := step a ha.le ha'.le h
  rwa [max_eq_left (show a-d/2 ≤ a by linarith)] at hh

theorem right_of_cover (hc : Cover) : RightFree (1/2) := by
  intro s hs
  obtain ⟨a,ha,hq⟩ := exists_between (lt_min hs (show (1:ℝ)/2 < 1 by norm_num))
  obtain ⟨d,K,hd,_,hk,hg⟩ := net_of_cover hc
  exact right_of_net ha (hq.trans_le (min_le_right _ _)) hd hk hg s
    (hq.trans_le (min_le_left _ _))

theorem RH_of_cover (hc : Cover) : RiemannHypothesis := RH_of_right (right_of_cover hc)

theorem W_of_cover (hc : Cover) : W := W_of_RH (RH_of_cover hc)

#check Cover
#check W_of_cover

end PsiGate

#print axioms PsiGate.net_step
#print axioms PsiGate.right_of_net
#print axioms PsiGate.right_of_cover
#print axioms PsiGate.RH_of_cover
#print axioms PsiGate.W_of_cover
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Filter Set Metric MeasureTheory ArithmeticFunction PrimeGate
open scoped Topology

namespace PsiGate

def Bills (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → a < 1 → ∃ C : ℝ, 0 ≤ C ∧ BillBound a C

theorem bills_of_power {b : ℝ} (hb : 1/2 ≤ b) (hp : Power b) : Bills b := by
  intro a ha _
  obtain ⟨K,hK,hf⟩ := hp a ha
  refine ⟨K,hK.le,fun N _ => ?_⟩
  have ht (i : ℕ) (hi : i < N) : |(i:ℝ)-total i| ≤ K*(N:ℝ)^a :=
    (hf i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) (by linarith : 0 ≤ a)) hK.le)
  have h := err_gap (Nat.zero_le N) ht
  have h0 : err 0 = 0 := by simp [err,bill]
  rw [h0,Nat.sub_zero] at h
  unfold err at h
  linarith [Nat.cast_nonneg (α := ℝ) N]

theorem right_of_bills {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) (h : Bills b) : RightFree b := by
  intro s hs
  obtain ⟨a,ha,hq⟩ := exists_between (lt_min hs hb')
  have ha' := hq.trans_le (min_le_right _ _)
  obtain ⟨C,hC,hf⟩ := h a ha ha'
  exact right_of_bill (hb.trans ha.le) ha'.le hC hf s (hq.trans_le (min_le_left _ _))

theorem right_iff_power {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ Power b :=
  ⟨power hb hb', fun h => right_of_bills hb hb' (bills_of_power hb h)⟩

theorem right_iff_bills {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ Bills b :=
  ⟨fun h => bills_of_power hb (power hb hb' h),right_of_bills hb hb'⟩

theorem RH_iff_power : RiemannHypothesis ↔ Power (1/2) :=
  ⟨fun h => power le_rfl (by norm_num) (right_of_RH h),
    fun h => RH_of_right ((right_iff_power le_rfl (by norm_num)).mpr h)⟩

theorem W_iff_power : W ↔ Power (1/2) := W_iff_RH.trans RH_iff_power

theorem W_iff_bills : W ↔ Bills (1/2) :=
  W_iff_power.trans ⟨bills_of_power le_rfl, fun h =>
    power le_rfl (by norm_num) (right_of_bills le_rfl (by norm_num) h)⟩

#check W_iff_power
#check W_iff_bills

end PsiGate

#print axioms PsiGate.bills_of_power
#print axioms PsiGate.right_of_bills
#print axioms PsiGate.right_iff_power
#print axioms PsiGate.right_iff_bills
#print axioms PsiGate.RH_iff_power
#print axioms PsiGate.W_iff_power
#print axioms PsiGate.W_iff_bills
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

def weight (a : ℕ → ℝ) (h n : ℕ) :=
  ∑ i ∈ range n, a i / ((i:ℝ)+1) * baseRow h (n-1-i)

def means (a : ℕ → ℝ) (h n : ℕ) := weight a h n / baseRow h n

theorem base_shift (h n : ℕ) :
    ((n:ℝ)+1) * baseRow h (n+1) = ((n:ℝ)+1+h) * baseRow h n := by
  cases h with
  | zero => simp [baseRow,rows]
  | succ h =>
    have hb := baseRatio h (n+1)
    rw [Nat.cast_succ] at hb
    rw [Nat.cast_succ]
    linear_combination hb + ((n:ℝ)+1+h+1) * baseRec h n

theorem weight_order (a : ℕ → ℝ) (h n : ℕ) :
    (((n:ℝ)+1)+h+1) * weight a h (n+1) - ((h:ℝ)+1) * weight a (h+1) (n+1)
      = rows (h+1) a n := by
  rw [weight,weight,Nat.add_sub_cancel,rows_kernel,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hb := baseRatio h (n-i)
  rw [Nat.cast_sub hn] at hb
  have hp : 0 < (i:ℝ)+1 := by positivity
  have hd : a i = a i / ((i:ℝ)+1) * ((i:ℝ)+1) := (div_mul_cancel₀ _ hp.ne').symm
  linear_combination (a i / ((i:ℝ)+1)) * hb - baseRow h (n-i) * hd

theorem means_order (a : ℕ → ℝ) (h n : ℕ) :
    (((n:ℝ)+1)+h+1) * (means a h (n+1) - means a (h+1) (n+1))
       = rows (h+1) a n / baseRow h (n+1) := by
  have hb := baseRatio h (n+1)
  rw [Nat.cast_succ] at hb
  have hp := baseRow_pos h (n+1)
  have hq := baseRow_pos (h+1) (n+1)
  rw [← weight_order,means,means]
  rw [mul_sub,sub_div,mul_div_assoc]
  congr 1
  rw [← mul_div_assoc,div_eq_div_iff hq.ne' hp.ne']
  linear_combination weight a (h+1) (n+1) * hb

end HarmGate

#print axioms HarmGate.base_shift
#print axioms HarmGate.weight_order
#print axioms HarmGate.means_order
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem one_term (a : ℕ → ℝ) (h n i : ℕ) (hi : i < n) :
    ((n:ℝ)+1) * (a i/((i:ℝ)+1) * baseRow (h+1) (n-i)) -
     ((n:ℝ)+1+(↑(h+1:ℕ):ℝ)) * (a i/((i:ℝ)+1) * baseRow (h+1) (n-1-i))
       = a i * baseRow h (n-i) := by
  let k := n-1-i
  have hk : n-i=k+1 := by unfold k; omega
  have he : (k:ℝ)+1=(n:ℝ)-i := by
    rw [← Nat.cast_sub hi.le,hk,Nat.cast_add,Nat.cast_one]
  have hb := baseRatio h (k+1)
  rw [Nat.cast_succ,he] at hb
  have hp : 0 < (i:ℝ)+1 := by positivity
  have hd : a i = a i / ((i:ℝ)+1) * ((i:ℝ)+1) := (div_mul_cancel₀ _ hp.ne').symm
  rw [hk,Nat.cast_succ]
  change _ - _ * (_ * baseRow (h+1) k) = _
  linear_combination
    (((n:ℝ)+1+h+1) * (a i / ((i:ℝ)+1))) * baseRec h k +
      (a i / ((i:ℝ)+1)) * hb - baseRow h (k+1) * hd

theorem weight_step (a : ℕ → ℝ) (h n : ℕ) :
    ((n:ℝ)+1) * weight a h (n+1) - ((n:ℝ)+1+h) * weight a h n
      = rows h a n := by
  have hn : ((n:ℝ)+1) * (a n / ((n:ℝ)+1)) = a n :=
    mul_div_cancel₀ _ (by positivity)
  cases h with
  | zero =>
    simp only [weight,baseRow,rows,sum_range_succ,mul_one,mul_add,Nat.cast_zero,add_zero]
    linarith
  | succ h =>
    rw [weight,weight,Nat.add_sub_cancel,rows_kernel,sum_range_succ,sum_range_succ (n := n),
        Nat.sub_self,baseZero,baseZero,mul_one,mul_one,mul_add,hn,add_sub_right_comm]
    congr 1
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => one_term a h n i (mem_range.mp hi)

theorem means_step (a : ℕ → ℝ) (h n : ℕ) :
    ((n:ℝ)+1+h) * (means a h (n+1) - means a h n)
      = rows h a n / baseRow h n := by
  have hp := baseRow_pos h (n+1)
  have hq := baseRow_pos h n
  rw [← weight_step,means,means,mul_sub,sub_div]
  rw [← mul_div_assoc,← mul_div_assoc]
  congr 1
  rw [div_eq_div_iff hp.ne' hq.ne']
  linear_combination -(weight a h (n+1)) * base_shift h n

end HarmGate

#print axioms HarmGate.one_term
#print axioms HarmGate.weight_step
#print axioms HarmGate.means_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

def rise (a : ℕ → ℝ) (h N : ℕ) : ℝ :=
  ((N:ℝ)+h) * (means a h N - means a h (N-1))

def drop (a : ℕ → ℝ) (h N : ℕ) : ℝ :=
  ((h:ℝ)/N) * (((N:ℝ)+h) * (means a (h-1) N - means a h N))

theorem rise_ratio (a : ℕ → ℝ) (h : ℕ) {N : ℕ} (hn : 0 < N) :
    rise a h N = rows h a (N-1) / baseRow h (N-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [rise,Nat.cast_succ,Nat.succ_sub_one] using means_step a h n

theorem base_swap (h n : ℕ) :
    ((n:ℝ)+1) * baseRow h (n+1) = ((h:ℝ)+1) * baseRow (h+1) n := by
  rw [base_shift,← baseRatio]
  ring

theorem drop_ratio (a : ℕ → ℝ) {h N : ℕ} (hh : 0 < h) (hn : 0 < N) :
    drop a h N = rows h a (N-1) / baseRow h (N-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hp := baseRow_pos k (n+1)
  have hq := baseRow_pos (k+1) n
  simp only [drop,Nat.cast_succ,Nat.succ_sub_one,← add_assoc]
  rw [means_order,div_mul_div_comm, div_eq_div_iff (by positivity) hq.ne']
  linear_combination -(rows (k+1) a n) * base_swap k n

theorem rise_eq_drop (a : ℕ → ℝ) {h N : ℕ} (hh : 0 < h) (hn : 0 < N) :
    rise a h N = drop a h N := by
  rw [rise_ratio a h hn,drop_ratio a hh hn]

theorem ratio_original {N : ℕ} (hn : 0 < N) (h : ℕ) :
    rise liouvilleSeq h N = (D h N:ℝ)/(B h N:ℝ) := by
  rw [rise_ratio _ _ hn]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one,D_cast,B_cast]

end HarmGate

#print axioms HarmGate.rise_ratio
#print axioms HarmGate.base_swap
#print axioms HarmGate.drop_ratio
#print axioms HarmGate.rise_eq_drop
#print axioms HarmGate.ratio_original
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

def Test (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H,
    ∀ j : ℕ, 1 ≤ j → j ≤ 24*h → g h (j*2^h) ≤ ((2:ℝ)^h)^(-alpha m)

theorem W_iff_rise : W ↔ Test (rise liouvilleSeq) := by
  unfold W Test
  refine forall_congr' fun m => forall_congr' fun hm =>
    exists_congr fun H => and_congr_right fun _ =>
      forall_congr' fun h => forall_congr' fun _ => ?_
  rw [WAt_iff hm]
  unfold InputAt
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  have hj' : 0 < j := hj
  rw [rise_ratio _ _ (by positivity : 0 < j*2^h), div_le_iff₀ (baseRow_pos _ _)]

theorem test_iff_drop : Test (rise liouvilleSeq) ↔ Test (drop liouvilleSeq) := by
  unfold Test
  refine forall_congr' fun m => forall_congr' fun _ =>
    exists_congr fun H => and_congr_right fun hH =>
      forall_congr' fun h => forall_congr' fun hh =>
        forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  have hj' : 0 < j := hj
  rw [rise_eq_drop _ (show 0 < h by omega) (by positivity : 0 < j*2^h)]

theorem W_iff_drop : W ↔ Test (drop liouvilleSeq) := W_iff_rise.trans test_iff_drop

theorem RH_iff_drop : RiemannHypothesis ↔ Test (drop liouvilleSeq) :=
  W_iff_RH.symm.trans W_iff_drop

#check means
#check ratio_original
#check RH_iff_drop

end HarmGate

#print axioms HarmGate.W_iff_rise
#print axioms HarmGate.test_iff_drop
#print axioms HarmGate.W_iff_drop
#print axioms HarmGate.RH_iff_drop
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem balance (a : ℕ → ℝ) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    ((n:ℝ)+h) * means a h n =
    (n:ℝ) * means a h (n-1) + (h:ℝ) * means a (h-1) n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < (n:ℝ)+h := by positivity
  have hv := rise_eq_drop a hh hn
  rw [rise,drop, mul_left_comm] at hv
  have ht := mul_left_cancel₀ hs.ne' hv
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne'] at ht
  linarith

theorem cross (a : ℕ → ℝ) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    rise a h n = (h:ℝ)*(means a (h-1) n - means a h (n-1)) := by
  unfold rise
  linarith [balance a hh hn]

theorem weight_rows (a : ℕ → ℝ) (h n : ℕ) :
    weight a h (n+1) = rows (h+1) (fun i => a i / ((i:ℝ)+1)) n := by
  rw [rows_kernel,weight,Nat.add_sub_cancel]

theorem weight_rec (a : ℕ → ℝ) (h n : ℕ) :
    weight a (h+1) (n+1) = weight a (h+1) n + weight a h (n+1) := by
  cases n with
  | zero => simp [weight,baseZero]
  | succ n => rw [weight_rows,weight_rows,weight_rows,rows_rec]

theorem weight_eq (a : ℕ → ℝ) (h n : ℕ) :
    weight a h n = baseRow h n * means a h n := by
  rw [means,mul_div_cancel₀ _ (baseRow_pos _ _).ne']

theorem weight_mul_balance (a : ℕ → ℝ) (h n : ℕ) :
    baseRow (h+1) (n+1)*means a (h+1) (n+1) =
    baseRow (h+1) n * means a (h+1) n + baseRow h (n+1) * means a h (n+1) := by
  rw [← weight_eq,← weight_eq,← weight_eq,weight_rec]

#check cross

end HarmGate

#print axioms HarmGate.balance
#print axioms HarmGate.cross
#print axioms HarmGate.weight_rows
#print axioms HarmGate.weight_rec
#print axioms HarmGate.weight_eq
#print axioms HarmGate.weight_mul_balance
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem square_id (p q b u v w : ℝ) (hb : b = p+q) (ha : b*w=p*u+q*v) :
    p*u^2+q*v^2-b*w^2 = p*(w-u)*(v-u) := by
  linear_combination -(v+w) * ha + v*w*hb

theorem local_square (a : ℕ → ℝ) (h n : ℕ) :
    baseRow (h+1) n * (means a (h+1) n)^2 +
    baseRow h (n+1) * (means a h (n+1))^2 -
    baseRow (h+1) (n+1) * (means a (h+1) (n+1))^2 =
      baseRow (h+1) n * (rise a (h+1) (n+1))^2 /
        (((h:ℝ)+1)*((n:ℝ)+1+((h:ℝ)+1))) := by
  rw [square_id _ _ _ _ _ _ (baseRec h n) (weight_mul_balance a h n)]
  have hr := cross a (Nat.succ_pos h) (Nat.succ_pos n)
  rw [Nat.succ_sub_one,Nat.succ_sub_one,Nat.cast_succ] at hr
  have hs : rise a (h+1) (n+1) =
      ((n:ℝ)+1+((h:ℝ)+1)) * (means a (h+1) (n+1)-means a (h+1) n) := by
    rw [rise,Nat.succ_sub_one,Nat.cast_succ,Nat.cast_succ]
  rw [eq_div_iff (by positivity),sq]
  conv_rhs =>
    arg 2
    lhs
    rw [hr]
  conv_rhs =>
    arg 2
    rhs
    rw [hs]
  ring

def squareData (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1) * ((means a 0 (n+1))^2 - (means a 0 n)^2)

def gap (a : ℕ → ℝ) (h n : ℕ) : ℝ :=
  weight (squareData a) h n - baseRow h n * (means a h n)^2

theorem gap_start (a : ℕ → ℝ) (n : ℕ) : gap a 0 n = 0 := by
  have hp (i : ℕ) : ((i:ℝ)+1) ≠ 0 := by positivity
  have he : weight (squareData a) 0 n =
      ∑ i ∈ range n, ((means a 0 (i+1))^2 - (means a 0 i)^2) := by
    unfold weight
    refine sum_congr rfl fun i _ => ?_
    rw [squareData,mul_div_cancel_left₀ _ (hp i)]
    exact mul_one _
  rw [gap,he,sum_range_sub (fun i => (means a 0 i)^2)]
  have hz : means a 0 0 = 0 := by simp [means,weight]
  simp [hz,baseRow,rows]

theorem gap_left (a : ℕ → ℝ) (h : ℕ) : gap a h 0 = 0 := by
  simp [gap,means,weight]

theorem gap_rec (a : ℕ → ℝ) (h n : ℕ) :
    gap a (h+1) (n+1) = gap a (h+1) n + gap a h (n+1) +
      baseRow (h+1) n * (rise a (h+1) (n+1))^2 /
         (((h:ℝ)+1)*((n:ℝ)+1+((h:ℝ)+1))) := by
  rw [← local_square]
  unfold gap
  rw [weight_rec]
  ring

end HarmGate

#print axioms HarmGate.square_id
#print axioms HarmGate.local_square
#print axioms HarmGate.gap_start
#print axioms HarmGate.gap_left
#print axioms HarmGate.gap_rec
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem base_first (n : ℕ) : baseRow 1 n = (n:ℝ)+1 := by
  simp [baseRow,rows,inc,pref]

theorem gap_energy (n : ℕ) :
    gap liouvilleSeq 1 n = RawGate.energy 0 (n+1) := by
  induction n with
  | zero => simp [gap_left,RawGate.energy]
  | succ n ih =>
    have h := gap_rec liouvilleSeq 0 n
    have hr := rise_ratio liouvilleSeq 1 (Nat.succ_pos n)
    rw [Nat.succ_sub_one,← D_cast,← partialL_D,base_first] at hr
    rw [gap_start,hr,base_first,Nat.cast_zero,zero_add,add_zero] at h
    rw [h,ih]
    unfold RawGate.energy
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    congr 1
    rw [zero_mul,add_zero,sq_abs,Nat.cast_succ]
    field_simp
    ring

theorem energy_gap (N : ℕ) :
    RawGate.energy 0 N = gap liouvilleSeq 1 (N-1) := by
  cases N with
  | zero => simp [RawGate.energy,gap_left]
  | succ n => rw [Nat.succ_sub_one,gap_energy]

theorem first_average (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), means a 0 i = weight a 1 n := by
  induction n with
  | zero => simp [means,weight]
  | succ n ih =>
    rw [sum_range_succ,ih,weight_rec a 0 n]
    simp [means,baseRow,rows]

theorem square_average (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), (means a 0 i)^2 = weight (squareData a) 1 n := by
  rw [← first_average]
  refine sum_congr rfl fun i _ => ?_
  have h := gap_start a i
  rw [gap,sub_eq_zero] at h
  change _ = weight (squareData a) 0 i / baseRow 0 i
  rw [h]
  simp [baseRow,rows]

def variance (a : ℕ → ℝ) (N : ℕ) (c : ℝ) :=
  ∑ i ∈ range N, (means a 0 i - c)^2

theorem variance_split (a : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    variance a N c = gap a 1 (N-1) + N * (means a 1 (N-1) - c)^2 := by
  cases N with
  | zero => simp [variance,gap_left]
  | succ n =>
    rw [variance,Nat.succ_sub_one]
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,first_average,
       square_average,sum_const,card_range,nsmul_eq_mul,weight_eq a 1,gap,base_first,
       Nat.cast_succ]
    ring

end HarmGate

#print axioms HarmGate.base_first
#print axioms HarmGate.gap_energy
#print axioms HarmGate.energy_gap
#print axioms HarmGate.first_average
#print axioms HarmGate.square_average
#print axioms HarmGate.variance_split
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

def Fit (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
             ∃ c : ℝ, variance liouvilleSeq N c ≤ (N:ℝ)^(2*a-1)

theorem variational (N : ℕ) :
    IsLeast (Set.range (variance liouvilleSeq N)) (RawGate.energy 0 N) := by
  constructor
  · refine ⟨means liouvilleSeq 1 (N-1),?_⟩
    rw [variance_split,energy_gap,sub_self]
    ring
  rintro _ ⟨c,rfl⟩
  rw [variance_split,energy_gap]
  exact le_add_of_nonneg_right (by positivity)

theorem square_iff_fit (b : ℝ) : RawGate.SparseSquare b ↔ Fit b := by
  constructor
  · intro h a ha L
    obtain ⟨N,hn,he⟩ := h a ha L
    obtain ⟨c,hc⟩ := (variational N).1
    exact ⟨N,hn,c,hc.le.trans he⟩
  · intro h a ha L
    obtain ⟨N,hn,c,hc⟩ := h a ha L
    exact ⟨N,hn,((variational N).2 (Set.mem_range_self c)).trans hc⟩

theorem RH_iff_fit : RiemannHypothesis ↔ Fit (1/2) :=
  RawGate.RH_iff_square.trans (square_iff_fit _)

theorem W_iff_fit : W ↔ Fit (1/2) :=
  RawGate.W_iff_square.trans (square_iff_fit _)

#check Fit
#check variational
#check W_iff_fit

end HarmGate

#print axioms HarmGate.variational
#print axioms HarmGate.square_iff_fit
#print axioms HarmGate.RH_iff_fit
#print axioms HarmGate.W_iff_fit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem row_kernel_L (d n : ℕ) : (D (d+2) (n+1) : ℝ) =
    ∑ i ∈ range (n+1), partialL (i+1) * baseRow d (n-i) := by
  rw [D_cast,rows,rows_kernel]
  refine sum_congr rfl fun i _ => ?_
  rw [partialL_D,D_cast]
  rfl

theorem row_kernel_base (d n : ℕ) : baseRow (d+2) n =
    ∑ i ∈ range (n+1), ((i:ℝ)+1) * baseRow d (n-i) := by
  change rows (d+1) (inc (fun _ => 1)) n = _
  rw [rows_kernel]
  simp [inc,pref]

theorem base_tail (d k m : ℕ) :
    ((m:ℝ)+1) * baseRow d k ≤ baseRow (d+1) (k+m) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,Nat.add_zero]
    cases k with
    | zero => rw [baseZero,baseZero]
    | succ k =>
      rw [baseRec]
      exact le_add_of_nonneg_left (baseRow_pos _ _).le
  | succ m ih =>
    rw [show k+m.succ = k+m+1 by omega,baseRec,Nat.cast_succ,add_mul]
    exact add_le_add ih (by rw [one_mul]; exact baseRow_mono_index d (by omega))

theorem cell_le (d n i : ℕ) (hi : i ∈ range (n+1)) :
    ((i:ℝ)+1+1)*baseRow d (n-i) ≤ baseRow (d+1) (n+1) := by
  have h := base_tail d (n-i) (i+1)
  rw [Nat.cast_succ,show n-i+(i+1) = n+1 by have := mem_range.mp hi; omega] at h
  exact h

end HarmGate

#print axioms HarmGate.row_kernel_L
#print axioms HarmGate.row_kernel_base
#print axioms HarmGate.base_tail
#print axioms HarmGate.cell_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem energy_shift (n : ℕ) :
    RawGate.energy 0 (n+1) =
      ∑ i ∈ range n, (partialL (i+1))^2 / (((i:ℝ)+1)*((i:ℝ)+1+1)) := by
  induction n with
  | zero => simp [RawGate.energy]
  | succ n ih =>
    unfold RawGate.energy at ih ⊢
    rw [Nat.add_sub_cancel] at ih
    rw [Nat.add_sub_cancel,sum_Icc_succ_top (by omega : 1 ≤ n+1),ih,sum_range_succ]
    simp only [zero_mul,add_zero,sq_abs,Nat.cast_succ]

def diag (i : ℕ) := ((i:ℝ)+1)*((i:ℝ)+1+1)

theorem projected (d n : ℕ) :
    (D (d+2) (n+1):ℝ)^2 ≤ RawGate.energy 0 (n+2) *
        (baseRow (d+1) (n+1) * baseRow (d+2) n) := by
  let u (i : ℕ) := partialL (i+1) / √(diag i)
  let v (i : ℕ) := √(diag i) * baseRow d (n-i)
  have hp (i) : 0 < diag i := by unfold diag; positivity
  have he : ∑ i ∈ range (n+1), u i * v i = (D (d+2) (n+1):ℝ) := by
    rw [row_kernel_L]
    refine sum_congr rfl fun i _ => ?_
    unfold u v
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.2 (hp i)).ne']
  have hu : ∑ i ∈ range (n+1), (u i)^2 = RawGate.energy 0 (n+2) := by
    rw [energy_shift (n+1)]
    refine sum_congr rfl fun i _ => ?_
    unfold u
    rw [div_pow,Real.sq_sqrt (hp i).le]
    rfl
  have hv : ∑ i ∈ range (n+1), (v i)^2 ≤
        baseRow (d+1) (n+1) * baseRow (d+2) n := by
    rw [row_kernel_base d n,mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold v
    rw [mul_pow,Real.sq_sqrt (hp i).le]
    refine le_trans (b := (((i:ℝ)+1+1)*baseRow d (n-i)) *
        (((i:ℝ)+1)*baseRow d (n-i))) ?_ ?_
    · exact le_of_eq (by unfold diag; ring)
    exact mul_le_mul_of_nonneg_right (cell_le d n i hi)
      (mul_nonneg (by positivity) (baseRow_pos _ _).le)
  rw [← he,← hu]
  exact (sum_mul_sq_le_sq_mul_sq _ u v).trans
    (mul_le_mul_of_nonneg_left hv (sum_nonneg fun _ _ => sq_nonneg _))

end HarmGate

#print axioms HarmGate.energy_shift
#print axioms HarmGate.projected
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real

namespace HarmGate

theorem point_bound {h N : ℕ} (hh : 2 ≤ h) (hn : 0 < N) :
    (N:ℝ) * (rise liouvilleSeq h N)^2 ≤ (h:ℝ) * RawGate.energy 0 (N+1) := by
  rw [ratio_original hn, div_pow,← mul_div_assoc]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [B_cast,div_le_iff₀ (pow_pos (baseRow_pos _ _) _),Nat.cast_succ]
  have hb := base_swap (d+1) n
  rw [← Nat.cast_succ (d+1)] at hb
  refine (mul_le_mul_of_nonneg_left (projected d n) (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  apply le_of_eq
  change ((n:ℝ)+1)*(RawGate.energy 0 (n+2) * (baseRow (d+1) (n+1)*baseRow (d+2) n)) =
        (↑(d+2:ℕ):ℝ)*RawGate.energy 0 (n+2)*(baseRow (d+2) n)^2
  linear_combination (RawGate.energy 0 (n+2) * baseRow (d+2) n) * hb

theorem point_fit {h N : ℕ} (hh : 2 ≤ h) (hn : 0 < N) (c : ℝ) :
    (N:ℝ) * (drop liouvilleSeq h N)^2 ≤ (h:ℝ) * variance liouvilleSeq (N+1) c := by
  rw [← rise_eq_drop _ (by omega : 0 < h) hn]
  exact (point_bound hh hn).trans (mul_le_mul_of_nonneg_left
    ((variational (N+1)).2 (Set.mem_range_self c)) (Nat.cast_nonneg _))

#check point_bound
#check point_fit

end HarmGate

#print axioms HarmGate.point_bound
#print axioms HarmGate.point_fit
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction

namespace FlipGate

def col (p : ℕ) : ℕ → ℕ → ℤ
  | 0, i => D 1 ((i+1)/p)
  | d+1, i => ∑ j ∈ range (i+1), col p d j

def Large (h p : ℕ) : Prop := (24*h*2^h / p + 1)^3 ≤ 2^h

def Cancel (h : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, Large h p) ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ 24*h →
    D h (j*2^h) + 2 * ∑ p ∈ S, col p (h-1) (j*2^h-1) ≤ 0

def Affordable : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ H : ℕ, ∀ h ≥ H, ∃ S : Finset ℕ,
    Cancel h S ∧ (m*2*h*S.card)^(3*m) ≤ (2^h)^(m+1)

def Cheap : Prop :=
  ∀ c K : ℝ, 1/3 < c → 0 < K → ∀ᶠ h : ℕ in atTop,
    ∃ S : Finset ℕ, Cancel h S ∧
        K*2*h*S.card ≤ ((2:ℝ)^h)^c

theorem col_bound {p i : ℕ} (d : ℕ) {M : ℝ}
    (hb : ∀ j : ℕ, j ≤ i → |partialL ((j+1)/p)| ≤ M) :
    |(col p d i : ℝ)| ≤ M * baseRow d i := by
  induction d generalizing i with
  | zero =>
    rw [col,← partialL_D,show baseRow 0 i = 1 from rfl,mul_one]
    exact hb i le_rfl
  | succ d ih =>
    rw [col,Int.cast_sum,baseRow_step, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
      ih fun n hn => hb n (hn.trans (Nat.le_of_lt_succ (mem_range.mp hj))))

theorem cut_power {a : ℝ} (ha : 0 ≤ a) {h u : ℕ} (hu : (u+1)^3 ≤ 2^h) :
    ((u:ℝ)+1)^a ≤ ((2:ℝ)^h)^(a/3) := by
  have hh : ((u:ℝ)+1)^3 ≤ (2:ℝ)^h := by exact_mod_cast hu
  have he := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ a/3 by positivity)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (u:ℝ)+1)] at he
  rwa [show ((3:ℕ):ℝ)*(a/3)=a by push_cast; ring] at he

#check Affordable
#check Cancel

end FlipGate

#print axioms FlipGate.col_bound
#print axioms FlipGate.cut_power
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction

namespace FlipGate

theorem affordable_cost {m h n : ℕ} {c K : ℝ} (hm : 1 ≤ m)
    (hk' : K ≤ m) (hc : (m:ℝ)+1 ≤ c*(3*m))
    (hcost : (m*2*h*n)^(3*m) ≤ (2^h)^(m+1)) :
    K*2*h*n ≤ ((2:ℝ)^h)^c := by
  refine le_trans (b := (m:ℝ)*2*h*n) (by gcongr) ?_
  have hcost' : ((m:ℝ)*2*h*n)^(3*m) ≤ ((2:ℝ)^h)^(m+1) := by exact_mod_cast hcost
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : 3*m ≠ 0)).mp ?_
  refine hcost'.trans ?_
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)^h),
    ← Real.rpow_natCast ((2:ℝ)^h) (m+1)]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  push_cast
  exact hc

theorem cheap_of_affordable (hw : Affordable) : Cheap := by
  intro c K hc hk
  have hpos : 0 < 3*c-1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max K (1/(3*c-1)))
  have hk' : K < m := (le_max_left _ _).trans_lt hm
  have hd : 1 < (m:ℝ)*(3*c-1) :=
    (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hm)
  have hm' : 1 ≤ m := Nat.pos_of_ne_zero fun he => by
    rw [he,Nat.cast_zero] at hk'
    linarith
  obtain ⟨H,hH⟩ := hw m hm'
  filter_upwards [eventually_ge_atTop H] with h hh
  obtain ⟨S,hs,ht⟩ := hH h hh
  exact ⟨S,hs,affordable_cost hm' hk'.le (by linarith) ht⟩

theorem col_power {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K)
    (ht : ∀ n : ℕ, |partialL n| ≤ K*((n:ℝ)+1)^a)
    {h p i : ℕ} (hp : Large h p) (hi : i+1 ≤ 24*h*2^h) :
    |(col p (h-1) i : ℝ)| ≤ K*((2:ℝ)^h)^(a/3)*baseRow (h-1) i := by
  apply col_bound
  intro j hj
  refine (ht _).trans (mul_le_mul_of_nonneg_left (cut_power ha ?_) hK.le)
  have he : (j+1)/p ≤ (24*h*2^h)/p := Nat.div_le_div_right (by omega : j+1 ≤ 24*h*2^h)
  unfold Large at hp
  exact le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ he) _) hp

end FlipGate

#print axioms FlipGate.affordable_cost
#print axioms FlipGate.cheap_of_affordable
#print axioms FlipGate.col_power
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction

namespace FlipGate

theorem normalized {h i : ℕ} (hh : 1 ≤ h) (hi : 2^h ≤ i+1) :
    ((2:ℝ)^h) * baseRow (h-1) i ≤ (h:ℝ) * baseRow h i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hu : (2:ℝ)^d.succ ≤ (i:ℝ)+1 := by exact_mod_cast hi
  rw [Nat.succ_sub_one,Nat.cast_succ,← baseRatio]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d])
    (baseRow_pos _ _).le

theorem cancel_bound {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K)
    (ht : ∀ n : ℕ, |partialL n| ≤ K*((n:ℝ)+1)^a)
    {h : ℕ} (hh : 1 ≤ h) {S : Finset ℕ} (hs : Cancel h S)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 24*h) :
    ((2:ℝ)^h) * rows h liouvilleSeq (j*2^h-1) ≤
       (K*2*h*S.card) * ((2:ℝ)^h)^(a/3) * baseRow h (j*2^h-1) := by
  have hl : 2^h ≤ j*2^h := Nat.le_mul_of_pos_left _ hj
  have hu : j*2^h ≤ 24*h*2^h := Nat.mul_le_mul_right _ hj'
  have hN : 0 < j*2^h := lt_of_lt_of_le (by positivity) hl
  have hc := hs.2 j hj hj'
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [e,Nat.succ_sub_one] at hc ⊢
  rw [e] at hl hu
  rw [← Int.cast_le (R := ℝ), Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_zero,D_cast] at hc
  norm_num at hc
  have he : -(∑ p ∈ S, (col p (h-1) i : ℝ)) ≤
      S.card*(K*((2:ℝ)^h)^(a/3)*baseRow (h-1) i) := by
    rw [← nsmul_eq_mul,← sum_const,← sum_neg_distrib]
    refine sum_le_sum fun p hp => ?_
    exact (neg_le_abs _).trans (col_power ha hK ht (hs.1 p hp) hu)
  have hl' : rows h liouvilleSeq i ≤
      2 * (S.card*(K*((2:ℝ)^h)^(a/3)*baseRow (h-1) i)) := by linarith
  refine (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (2:ℝ)^h)).trans ?_
  have hn := mul_le_mul_of_nonneg_left (normalized hh hl)
    (by positivity : 0 ≤ K*2*S.card*((2:ℝ)^h)^(a/3))
  linarith only [hn]

end FlipGate

#print axioms FlipGate.normalized
#print axioms FlipGate.cancel_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction

namespace FlipGate

theorem cost_input {a K c : ℝ} (ha : 0 ≤ a) (hK : 0 < K)
    (ht : ∀ n : ℕ, |partialL n| ≤ K*((n:ℝ)+1)^a)
    {m h : ℕ} (hh : 1 ≤ h) {S : Finset ℕ} (hs : Cancel h S)
    (hcost : K*2*h*S.card ≤ ((2:ℝ)^h)^c)
    (hgap : c+a/3 ≤ nu m) :
    InputAt h (((2:ℝ)^h)^(-alpha m)) := by
  intro j hj hj'
  have hp : 0 < (2:ℝ)^h := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine (cancel_bound ha hK ht hh hs hj hj').trans ?_
  have hr : (2:ℝ)^h * ((2:ℝ)^h)^(-alpha m) = ((2:ℝ)^h)^nu m := by
    rw [nu,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]
  rw [← mul_assoc ((2:ℝ)^h),hr]
  refine mul_le_mul_of_nonneg_right ?_ (baseRow_pos _ _).le
  have hl := mul_le_mul_of_nonneg_right hcost (Real.rpow_pos_of_pos hp (a/3)).le
  rw [← Real.rpow_add hp] at hl
  exact hl.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hgap)

theorem cheap_prior (hw : Cheap) {b : ℝ} (hb : 0 ≤ b)
    (hp : PrefixPower (fun n => liouville n) b)
    {m : ℕ} (hg : 1+b < 3*nu m) : Prior m := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show b < 3*nu m-1 by linarith)
  obtain ⟨K,hK,h⟩ := hp a ha
  have ht (n : ℕ) : |partialL n| ≤ K*((n:ℝ)+1)^a := by
    rw [RawGate.partialL_range]
    exact h n
  filter_upwards [hw (nu m-a/3) K (by linarith) hK,eventually_ge_atTop 1] with h hs hh
  obtain ⟨S,hS,hc⟩ := hs
  exact cost_input (by linarith) hK ht hh hS hc (by linarith)

theorem gap_nu {n : ℕ} (hn : 1 ≤ n) :
    1+nu n < 3*nu (n+1) := by
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  unfold nu alpha
  rw [Nat.cast_succ]
  field_simp
  nlinarith

end FlipGate

#print axioms FlipGate.cost_input
#print axioms FlipGate.cheap_prior
#print axioms FlipGate.gap_nu
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction

namespace FlipGate

theorem prior_next (hw : Cheap) {n : ℕ} (hn : 1 ≤ n) (hp : Prior n) :
    Prior (n+1) := by
  have hpow : PrefixPower (fun j => liouville j) (nu n) := by
    by_cases h1 : n = 1
    · rw [h1,show nu 1 = 1 by norm_num [nu,alpha]]
      exact GridGate.prefix_zero
    have h2 : 2 ≤ n := by omega
    obtain ⟨H,hH⟩ := eventually_atTop.1 hp
    have hr : RightFree (nu n) := right_of_W_fixed h2
      (H := H) (fun h hh => (WAt_iff h2).mpr (hH h hh))
    exact liouville_power (nu_range h2).1.le (nu_range h2).2 hr
  have hpos : 0 ≤ nu n := by
    by_cases h1 : n = 1
    · rw [h1]; norm_num [nu,alpha]
    exact le_trans (by norm_num) (nu_range (by omega : 2 ≤ n)).1.le
  exact cheap_prior hw hpos hpow (gap_nu hn)

theorem W_of_cheap (hw : Cheap) : W := by
  have h : ∀ n : ℕ, Prior (n+1) := by
    intro n
    induction n with
    | zero => exact prior_one
    | succ n ih => exact prior_next hw (by omega) ih
  intro m hm
  have hp : Prior m := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using h (m-1)
  obtain ⟨H,hH⟩ := eventually_atTop.1 hp
  exact ⟨max H 1,le_max_right _ _,fun k hk =>
    (WAt_iff hm).mpr (hH k ((le_max_left _ _).trans hk))⟩

theorem W_of_affordable (hw : Affordable) : W :=
  W_of_cheap (cheap_of_affordable hw)

theorem RH_of_affordable (hw : Affordable) : RiemannHypothesis :=
  RH_of_W (W_of_affordable hw)

#check W_of_affordable
#check RH_of_affordable

end FlipGate

#print axioms FlipGate.prior_next
#print axioms FlipGate.W_of_cheap
#print axioms FlipGate.W_of_affordable
#print axioms FlipGate.RH_of_affordable
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction RawGate ShortGate

namespace BiasGate

def e2 (t : ℝ) := t^3/3+t^2/2+t/6
def e4 (t : ℝ) := t^5/5+t^4/2+t^3/3-t/30
def e6 (t : ℝ) := t^7/7+t^6/2+t^5/2-t^3/6+t/42
def e8 (t : ℝ) := t^9/9+t^8/2+2*t^7/3-7*t^5/15+2*t^3/9-t/30

def poly (x t : ℝ) :=
  630 * (-(x^8)*t+8*x^6*e2 t-18*x^4*e4 t+16*x^2*e6 t-5*e8 t)

theorem square_step {x t : ℝ} (hx : 0 < x) (ht : (t+1)^2 ≤ x^2) :
    poly x t + 630*x^8*shape ((t+1)^2/x^2) = poly x (t+1) := by
  rw [shape,if_pos ((div_le_one (by positivity : 0 < x^2)).mpr ht)]
  unfold poly e2 e4 e6 e8
  field_simp
  ring

theorem square_sum {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : (n:ℝ) ≤ x) :
    630*x^8 * ∑ i ∈ Icc 1 n, shape ((i:ℝ)^2/x^2) = poly x n := by
  induction n with
  | zero => simp [poly,e2,e4,e6,e8]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rw [sum_Icc_succ_top (Nat.succ_pos n),mul_add,ih (by linarith),Nat.cast_succ]
    exact square_step hx (by gcongr)

theorem exact_bias {m : ℕ} (hm : 0 < m) :
    630*(m:ℝ)^8 * bias (m^2) =
      -128*(m:ℝ)^9 + 315*(m:ℝ)^8 + 168*(m:ℝ)^5 - 460*(m:ℝ)^3 + 105*m := by
  have hp : 1 ≤ m^2 := by exact (show 0 < m^2 by positivity)
  have ht (k : ℕ) (hk : k ∉ Icc 1 m) : lifted shape 1 (m^2) (k*k) = 0 := by
    by_cases h0 : k = 0
    · simp [h0,lifted]
    have hl : m < k := by rw [mem_Icc] at hk; omega
    apply lifted_zero shape_stop (by decide : 1 ≤ 1) hp
    rw [sq]
    nlinarith
  have he : bias (m^2) = ∑ k ∈ Icc 1 m, shape ((k:ℝ)^2/(m:ℝ)^2) := by
    rw [bias,tsum_eq_sum ht]
    refine sum_congr rfl fun k hk => ?_
    have hh : k*k ≠ 0 := (Nat.mul_pos (mem_Icc.mp hk).1 (mem_Icc.mp hk).1).ne'
    rw [lifted,if_neg hh,one_mul,Nat.cast_pow,Nat.cast_mul,← sq]
  rw [he,square_sum (Nat.cast_pos.mpr hm) m le_rfl]
  unfold poly e2 e4 e6 e8
  ring

end BiasGate

#print axioms BiasGate.square_step
#print axioms BiasGate.square_sum
#print axioms BiasGate.exact_bias
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction RawGate ShortGate

namespace BiasGate

def linearPoly (x t : ℝ) :=
  6 * (-(x^4)*t+8*x^3*(t*(t+1)/2)-18*x^2*e2 t+16*x*(t*(t+1)/2)^2-5*e4 t)

theorem line_step {x t : ℝ} (hx : 0 < x) (ht : t+1 ≤ x) :
    linearPoly x t + 6*x^4*shape ((t+1)*(1/x)) = linearPoly x (t+1) := by
  have hh : (t+1)*(1/x) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one hx]
    exact ht
  rw [shape,if_pos hh]
  unfold linearPoly e2 e4
  field_simp
  ring

theorem line_sum {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : (n:ℝ) ≤ x) :
    6*x^4 * shapeSum n (1/x) = linearPoly x n := by
  induction n with
  | zero => simp [shapeSum,linearPoly,e2,e4]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rw [shapeSum,sum_Icc_succ_top (Nat.succ_pos n),mul_add,← shapeSum,
      ih (by linarith),Nat.cast_succ]
    exact line_step hx hn

theorem weight_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 (N-1), shapeW N n = shapeSum N (1/(N:ℝ)) := by
  have hu (m : ℕ) :
      ∑ n ∈ Icc 1 m, shapeW N n =
        shapeSum N (1/(N:ℝ))-shapeSum N (↑(m+1:ℕ)/(N:ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos m),ih,shapeW]
      ring
  rw [hu,Nat.sub_add_cancel hN,shape_end hN,sub_zero]

theorem weight_total {N : ℕ} (hN : 1 ≤ N) :
    6*(N:ℝ)^3 * ∑ n ∈ Icc 1 (N-1), shapeW N n =
                  3*(N:ℝ)^3-4*(N:ℝ)^2+1 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [weight_sum hN]
  apply mul_left_cancel₀ hp.ne'
  have h := line_sum hp N le_rfl
  unfold linearPoly e2 e4 at h
  linear_combination h

theorem weight_half {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 (N-1), shapeW N n ≤ 1/2 := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (show 0 < 6*(N:ℝ)^3 by positivity)
  rw [weight_total hN]
  nlinarith

end BiasGate

#print axioms BiasGate.line_step
#print axioms BiasGate.line_sum
#print axioms BiasGate.weight_sum
#print axioms BiasGate.weight_total
#print axioms BiasGate.weight_half
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction RawGate ShortGate

namespace BiasGate

def debt (c : ℝ) (N : ℕ) :=
  ∑ i ∈ Icc 1 (N-1), max (-partialL i - c) 0

theorem neg_main {m : ℕ} (hm : 1024 ≤ m) :
    bias (m^2) ≤ -(101/500)*(m:ℝ) := by
  have he : (1024:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (1:ℝ) ≤ m := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 630*(m:ℝ)^8 by positivity)
  rw [exact_bias (by omega : 0 < m)]
  have h1 : (m:ℝ)^5 ≤ (m:ℝ)^8 := pow_le_pow_right₀ hp (by decide)
  have h2 : (m:ℝ) ≤ (m:ℝ)^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (show 1 ≤ 8 by decide)
  have h3 := mul_le_mul_of_nonneg_right he (show 0 ≤ (m:ℝ)^8 by positivity)
  linarith only [h1,h2,h3,show 0 ≤ (m:ℝ)^3 by positivity,show 0 ≤ (m:ℝ)^8 by positivity]

theorem debt_lower {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    (N:ℝ)*(-bias N) ≤ 4*debt c N+(N:ℝ)*c/2 := by
  have hw := mul_le_mul_of_nonneg_left (weight_half hN)
    (show 0 ≤ (N:ℝ)*c by positivity)
  have he : (N:ℝ)*(-bias N) ≤
      4*debt c N + (N:ℝ)*c*(∑ i ∈ Icc 1 (N-1), shapeW N i) := by
    rw [← bias_parts hN,debt,← sum_neg_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    obtain ⟨ha,hb,_⟩ := shape_weight hl (by omega : i < N)
    have hh := (mul_le_mul_of_nonneg_left (le_max_left (-partialL i-c) 0) ha).trans
      (mul_le_mul_of_nonneg_right hb (le_max_right (-partialL i-c) 0))
    linarith only [hh]
  linarith only [hw,he]

theorem square_debt {m : ℕ} (hm : 1024 ≤ m) :
    (m:ℝ)^3/2000 ≤ debt (2*(m:ℝ)/5) (m^2) := by
  have hp : 0 < m := by omega
  have hn : 1 ≤ m^2 := by exact (show 0 < m^2 by positivity)
  have hh := debt_lower hn (by positivity : 0 ≤ 2*(m:ℝ)/5)
  rw [Nat.cast_pow] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left (neg_main hm) (sq_nonneg (m:ℝ))]

#check square_debt

end BiasGate

#print axioms BiasGate.neg_main
#print axioms BiasGate.debt_lower
#print axioms BiasGate.square_debt
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction RawGate ShortGate

namespace BiasGate

def events (m : ℕ) :=
  (Icc 1 (m^2-1)).filter fun i => 2*(m:ℝ)/5 < -partialL i

def Rare (d : ℝ) : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ (↑(events m).card:ℝ) ≤ ((↑(m^2:ℕ):ℝ))^(1-d)

theorem sum_debt (m : ℕ) :
    debt (2*(m:ℝ)/5) (m^2) = ∑ i ∈ events m, (-partialL i - 2*(m:ℝ)/5) := by
  unfold events debt
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with he
  · exact max_eq_left (by linarith)
  exact max_eq_right (by linarith)

theorem debt_count {d p K : ℝ} (hp : 0 ≤ p) (hk : 0 < K)
    (ht : ∀ i : ℕ, |partialL i| ≤ K*((i:ℝ)+1)^p)
    {m : ℕ} (hm : 1 ≤ m)
    (hr : (↑(events m).card:ℝ) ≤ ((↑(m^2:ℕ):ℝ))^(1-d)) :
    debt (2*(m:ℝ)/5) (m^2) ≤ K*(↑(m^2:ℕ):ℝ)^(p-d+1) := by
  have h1 : 0 < (↑(m^2:ℕ):ℝ) := by positivity
  rw [sum_debt]
  calc
    _ ≤ ∑ _i ∈ events m, K*(↑(m^2:ℕ):ℝ)^p := by
      refine sum_le_sum fun i hi => ?_
      have hl := (mem_Icc.mp (mem_filter.mp hi).1).2
      have h0 : 0 < m^2 := by positivity
      have hu : (i:ℝ)+1 ≤ (↑(m^2:ℕ):ℝ) := by exact_mod_cast (show i+1 ≤ m^2 by omega)
      exact (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m] :
        -partialL i-2*(m:ℝ)/5 ≤ -partialL i) (neg_le_abs _)).trans
        ((ht i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu hp) hk.le))
    _ ≤ (↑(m^2:ℕ):ℝ)^(1-d)*(K*(↑(m^2:ℕ):ℝ)^p) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add h1,show 1-d+p = p-d+1 by ring]

theorem debt_budget (m : ℕ) :
    RawGate.budget (-1) (m^2) ≤ 2*debt (2*(m:ℝ)/5) (m^2) + (m:ℝ)^3 := by
  have he : ∑ _i ∈ Icc 1 (m^2-1), (m:ℝ) ≤ (m:ℝ)^3 := by
    rw [sum_const,nsmul_eq_mul,show (m:ℝ)^3=(m:ℝ)^2*m by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Nat.card_Icc]
    exact_mod_cast (show m^2-1+1-1 ≤ m^2 by omega)
  refine le_trans ?_ (add_le_add (le_refl _) he)
  rw [RawGate.budget,debt,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp := Nat.cast_nonneg (α := ℝ) m
  have h1 := le_max_left (-partialL i - 2*(m:ℝ)/5) 0
  have h2 := le_max_right (-partialL i - 2*(m:ℝ)/5) 0
  rcases le_total 0 (partialL i) with hi|hi
  · rw [abs_of_nonneg hi]
    linarith
  rw [abs_of_nonpos hi]
  linarith

end BiasGate

#print axioms BiasGate.sum_debt
#print axioms BiasGate.debt_count
#print axioms BiasGate.debt_budget
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction RawGate ShortGate

namespace BiasGate

theorem cube (m : ℕ) :
    (m:ℝ)^3 = (↑(m^2:ℕ):ℝ)^((1:ℝ)/2+1) := by
  rw [Nat.cast_pow,Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
      Real.rpow_one,← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

theorem rare_pays {d b : ℝ} (hd : 0 < d) (hb : 1/2 ≤ b)
    (hp : PrefixPower (fun i => liouville i) b) (hr : Rare d) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∃ m : ℕ, L ≤ m ∧
      debt (2*(m:ℝ)/5) (m^2) ≤ K*(↑(m^2:ℕ):ℝ)^(b-d/2+1) := by
  obtain ⟨K,hK,hf⟩ := hp (b+d/2) (by linarith)
  have ht (i : ℕ) : |partialL i| ≤ K*((i:ℝ)+1)^(b+d/2) := by
    rw [partialL_range]
    exact hf i
  refine ⟨K,hK, fun L => ?_⟩
  obtain ⟨m,hm,hh⟩ := hr (max 1 L)
  refine ⟨m,by omega,?_⟩
  rw [show b-d/2+1=b+d/2-d+1 by ring]
  exact debt_count (by linarith : 0 ≤ b+d/2) hK ht (by omega) hh

theorem rare_step {d b : ℝ} (hd : 0 < d) (hb : 1/2 ≤ b)
    (hp : PrefixPower (fun i => liouville i) b) (hr : Rare d) :
    RightFree (max (1/2) (b-d/2)) := by
  let c := max (1/2) (b-d/2)
  have hc : 1/2 ≤ c := le_max_left _ _
  have hc' : b-d/2 ≤ c := le_max_right _ _
  obtain ⟨K,hK,h⟩ := rare_pays hd hb hp hr
  apply right_of_sparseL hc
  intro a ha L
  change c < a at ha
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (2*K+1)))
  obtain ⟨m,hm,hh⟩ := h (L+M+1)
  have hm1 : 1 ≤ m := by omega
  have hl : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_left m hm1
  have hx : (1:ℝ) ≤ (↑(m^2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m^2 by omega)
  have hp' : 0 < (↑(m^2:ℕ):ℝ) := zero_lt_one.trans_le hx
  have hu : 2*K+1 ≤ (↑(m^2:ℕ):ℝ)^(a-c) := hM (m^2) (by omega)
  refine ⟨m^2,by omega,-1,by norm_num,(debt_budget m).trans ?_⟩
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (show b-d/2+1 ≤ c+1 by linarith)
  have h2 := Real.rpow_le_rpow_of_exponent_le hx (show 1/2+1 ≤ c+1 by linarith)
  have h3 := mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hp' (c+1)).le
  rw [← Real.rpow_add hp',show a-c+(c+1) = a+1 by ring] at h3
  rw [cube]
  linarith only [h2,h3,hh,mul_le_mul_of_nonneg_left h1 hK.le]

end BiasGate

#print axioms BiasGate.cube
#print axioms BiasGate.rare_pays
#print axioms BiasGate.rare_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open DyadicCheck Finset Real Filter ArithmeticFunction RawGate ShortGate

namespace BiasGate

theorem rare_prefix {d : ℝ} (hd : 0 < d) (hr : Rare d) :
    PrefixPower (fun i => liouville i) (1/2) := by
  let a : ℝ := 1/2
  have ha' : a < 1 := by norm_num [a]
  have boot (n : ℕ) : PrefixPower (fun k => liouville k) (max a (1-(n:ℝ)*(d/2))) := by
    induction n with
    | zero => simpa [max_eq_right ha'.le] using GridGate.prefix_zero
    | succ n ih =>
      let b := max a (1-(n:ℝ)*(d/2))
      have hb : 1/2 ≤ b := le_max_left _ _
      have hb' : b ≤ 1 := max_le ha'.le (sub_le_self _ (by positivity))
      have he : max a (1-((n+1:ℕ):ℝ)*(d/2)) = max a (b-d/2) := by
        rw [Nat.cast_add,Nat.cast_one]
        unfold b
        rcases le_total a (1-(n:ℝ)*(d/2)) with h|h
        · rw [max_eq_right h]
          congr 1
          ring
        · rw [max_eq_left h,max_eq_left (show 1-((n:ℝ)+1)*(d/2) ≤ a by linarith),
            max_eq_left (show a-d/2 ≤ a by linarith)]
      rw [he]
      exact liouville_power (le_max_left _ _) (max_lt ha' (by linarith))
        (rare_step hd hb ih hr)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-a)/(d/2))
  have hl := (div_lt_iff₀ (by linarith : 0 < d/2)).mp hn
  have h := boot n
  rw [max_eq_left (show 1-(n:ℝ)*(d/2) ≤ a by linarith)] at h
  exact h

theorem not_rare {d : ℝ} (hd : 0 < d) : ¬ Rare d := by
  intro hr
  obtain ⟨K,_,h⟩ := rare_pays hd (le_refl ((1:ℝ)/2)) (rare_prefix hd hr) hr
  have ht := (tendsto_rpow_atTop (show 0 < d/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (2000*K)))
  obtain ⟨m,hm,hb⟩ := h (M+1024)
  have hm1 : 1 ≤ m := by omega
  have hl : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_left m hm1
  have hu : 2000*K < (↑(m^2:ℕ):ℝ)^(d/2) := hM (m^2) (by omega)
  have hp' : 0 < (↑(m^2:ℕ):ℝ) := by positivity
  have hv := mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos hp' (1/2-d/2+1))
  rw [← Real.rpow_add hp',show d/2+(1/2-d/2+1)=1/2+1 by ring,← cube m] at hv
  linarith only [square_debt (by omega : 1024 ≤ m),hb,hv]

theorem abundant {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, (↑(m^2:ℕ):ℝ)^(1-d) < (↑(events m).card:ℝ) := by
  have h := not_rare hd
  unfold Rare at h
  push Not at h
  exact eventually_atTop.2 h

#check abundant

end BiasGate

#print axioms BiasGate.rare_prefix
#print axioms BiasGate.not_rare
#print axioms BiasGate.abundant
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

theorem grid {N k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    (∑ j ∈ Icc 1 (N/k), f (k*j)) =
      ∑ n ∈ Icc 1 N, if k ∣ n then f n else 0 := by
  have he : (Icc 1 (N/k)).image (fun j => k*j) =
      (Icc 1 N).filter (fun n => k ∣ n) := by
    ext n
    rw [mem_image,mem_filter,mem_Icc]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      refine ⟨⟨Nat.mul_pos hk hj1,?_⟩,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hj2
    · rintro ⟨⟨hn,hu⟩,j,rfl⟩
      refine ⟨j,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hk).mpr ?_⟩,rfl⟩
      · by_contra! h
        rw [show j = 0 by omega,mul_zero] at hn
        omega
      rw [mul_comm]
      exact hu
  rw [← sum_filter,← he,sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h

theorem exchange (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 (N/k), f k (k*j)) =
      ∑ n ∈ Icc 1 N, ∑ k ∈ n.divisors, f k n := by
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if k ∣ n then f k n else 0 :=
      sum_congr rfl fun k hk => grid (mem_Icc.mp hk).1 (f k)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have he : (Icc 1 N).filter (fun k => k ∣ n) = n.divisors := by
        ext k
        rw [mem_filter,mem_Icc,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩⟩
      rw [← sum_filter,he]

theorem trim (N : ℕ) (f : ℕ → ℝ) (h : f 0 = 0) :
    (∑ n ∈ range (N+1), f n) = ∑ i ∈ Icc 1 N, f i := by
  have he : range (N+1) = insert 0 (Icc 1 N) := by
    ext i
    rw [mem_range,mem_insert,mem_Icc]
    omega
  rw [he,sum_insert (by simp),h,zero_add]

theorem total_eq (N : ℕ) : total N = ∑ i ∈ Icc 1 N, vonMangoldt i :=
  trim N vonMangoldt (by simp)

theorem total_log (N : ℕ) :
    (∑ k ∈ Icc 1 N, total (N/k)) = ∑ n ∈ Icc 1 N, Real.log n := by
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 (N/k), vonMangoldt (k*j/k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [total_eq]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_div_cancel_left j (mem_Icc.mp hk).1]
    _ = _ := by
      rw [exchange N (fun k n => vonMangoldt (n/k))]
      refine sum_congr rfl fun n _ => ?_
      rw [Nat.sum_div_divisors,vonMangoldt_sum]

end TailGate

#print axioms TailGate.grid
#print axioms TailGate.exchange
#print axioms TailGate.trim
#print axioms TailGate.total_eq
#print axioms TailGate.total_log
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

theorem log_floor (N : ℕ) :
    (N:ℝ)*Real.log ((N:ℝ)+1) ≤ (∑ k ∈ Icc 1 N, (↑(N/k:ℕ):ℝ)) + N := by
  have he (k : ℕ) (hk : 1 ≤ k) :
      (N:ℝ)*(Real.log ((k:ℝ)+1) - Real.log k) ≤ (↑(N/k:ℕ):ℝ)+1 := by
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
    rw [← Real.log_div (by positivity) hp.ne']
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
      (Nat.cast_nonneg N)).trans ?_
    have hd : (N:ℝ) ≤ ((↑(N/k:ℕ):ℝ)+1)*k := by
      exact_mod_cast (show N ≤ (N/k+1)*k by
        have h := Nat.mod_lt N hk
        have h' := Nat.div_add_mod N k
        rw [add_mul,one_mul,mul_comm (N/k)]
        omega)
    field_simp
    linarith
  have hl (m : ℕ) :
      ∑ k ∈ Icc 1 m, (Real.log ((k:ℝ)+1)-Real.log k) = Real.log ((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos m),ih,Nat.cast_succ]
      ring
  have h := sum_le_sum (s := Icc 1 N) fun k hk => he k (mem_Icc.mp hk).1
  rw [← mul_sum,hl,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc] at h
  simpa using h

theorem below_line {c : ℝ} (hc : 1 < c) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ total n < c*(n:ℝ) := by
  by_contra! h
  have hc' : 0 < c := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (c*(L+1)/(c-1)))
  have hp : (0:ℝ) < N := (Real.exp_pos _).trans hN
  have hh := (div_lt_iff₀ (by linarith : 0 < c-1)).mp
    ((Real.lt_log_iff_exp_lt hp).mpr hN)
  have hb (m : ℕ) : c*(m:ℝ) ≤ total m+c*L := by
    rcases le_total L m with hm|hm
    · exact (h m hm).trans (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hc'.le).trans
      (le_add_of_nonneg_left (total_nonneg m))
  have h1 := sum_le_sum (s := Icc 1 N) fun k _ => hb (N/k)
  rw [← mul_sum,sum_add_distrib,total_log,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel] at h1
  have h2 : (∑ n ∈ Icc 1 N, Real.log n) ≤ (N:ℝ)*Real.log N := by
    have hh' := sum_le_sum (s := Icc 1 N) (g := fun _ => Real.log N)
      fun n hn => Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
        (Nat.cast_le.mpr (mem_Icc.mp hn).2)
    simpa [Nat.card_Icc] using hh'
  have h3 := mul_le_mul_of_nonneg_left (log_floor N) hc'.le
  have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log hp
    (show (N:ℝ) ≤ (N:ℝ)+1 by linarith)) (mul_pos hc' hp).le
  linarith only [h1,h2,h3,h4,mul_lt_mul_of_pos_left hh hp]

end TailGate

#print axioms TailGate.log_floor
#print axioms TailGate.below_line
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

def swing (n : ℕ) : ℝ := 2*bill n - (n:ℝ)*total n

def roof (c K b : ℝ) (n : ℕ) : ℝ :=
  c*n*((n:ℝ)+1)+K*n*((n:ℝ)+1)^b

def rise (c K b : ℝ) (n : ℕ) : ℝ :=
  2*c*((n:ℝ)+1)+K*(1+b)*((n:ℝ)+1)^b

theorem tangent {x b : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    x*(x+1)^b ≤ (x+b)*x^b := by
  have hp := zero_lt_one.trans_le hx
  have h := rpow_one_add_le_one_add_mul_self
    (by linarith [show 0 < 1/x by positivity] : -1 ≤ 1/x) hb hb'
  have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ x*x^b by positivity)
  rw [mul_assoc,← Real.mul_rpow hp.le (by positivity : 0 ≤ 1+1/x),
    show x*(1+1/x) = x+1 by rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']] at hu
  refine hu.trans (le_of_eq ?_)
  field_simp

theorem roof_step {c K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (n : ℕ) : roof c K b (n+1) ≤ roof c K b n + rise c K b n := by
  have h := mul_le_mul_of_nonneg_left (tangent
    (show 1 ≤ (n:ℝ)+1 by simp) hb hb') hK
  unfold roof rise
  rw [Nat.cast_succ]
  linarith only [h]

theorem floor_rise {c K b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hu : swing n ≤ (1-b)*K*n*((n:ℝ)+1)^b)
    (hl : roof c K b n ≤ bill n) :
    rise c K b n ≤ total n := by
  unfold rise
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  unfold swing at hu
  unfold roof at hl
  linarith only [hu,hl]

theorem bill_step (n : ℕ) : bill (n+1) = bill n + total n := by
  have h := err_step n
  rw [err,err,Nat.cast_succ] at h
  linarith only [h]

theorem hold {c K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hu : ∀ n : ℕ, N ≤ n → swing n ≤ (1-b)*K*n*((n:ℝ)+1)^b)
    (hl : roof c K b N ≤ bill N) :
    ∀ n : ℕ, N ≤ n → roof c K b n ≤ bill n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hl
  | succ n hn ih =>
    rw [bill_step]
    exact (roof_step hK hb hb' n).trans
      (add_le_add ih (floor_rise (hN.trans hn) (hu n hn) ih))

end TailGate

#print axioms TailGate.tangent
#print axioms TailGate.roof_step
#print axioms TailGate.floor_rise
#print axioms TailGate.bill_step
#print axioms TailGate.hold
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

theorem cap {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hu : ∀ n : ℕ, N ≤ n → swing n ≤ (1-b)*K*n*((n:ℝ)+1)^b) :
    bill N ≤ roof (1/2) K b N := by
  by_contra! h
  let x := (N:ℝ)*((N:ℝ)+1)
  have hx : 0 < x := by unfold x; positivity
  let c := (1:ℝ)/2 + (bill N-roof (1/2) K b N)/x
  have hc : (1:ℝ)/2 < c := lt_add_of_pos_right _ (div_pos (sub_pos.mpr h) hx)
  have hl : roof c K b N ≤ bill N := by
    have he := div_mul_cancel₀ (bill N-roof (1/2) K b N) hx.ne'
    unfold c roof
    unfold x roof at he
    linarith only [he]
  have hp := hold hK hb hb' hN hu hl
  obtain ⟨n,hn,ht⟩ := below_line (show 1 < 2*c by linarith) N
  have hr := floor_rise (hN.trans hn) (hu n hn) (hp n hn)
  unfold rise at hr
  linarith only [ht,hr,hc,show 0 ≤ K*(1+b)*((n:ℝ)+1)^b by positivity]

theorem roof_bill {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → roof (1/2) K b n ≤
      (n:ℝ)^2/2+(1+2*K)*n*(n:ℝ)^b := by
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.one_le_rpow hn' hb
  have h2 : ((n:ℝ)+1)^b ≤ 2*(n:ℝ)^b := by
    calc
      _ ≤ (2*(n:ℝ))^b := Real.rpow_le_rpow (by positivity) (by linarith) hb
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb'
  unfold roof
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ K*n by positivity),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n), hn']

theorem bill_of_swing {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ n : ℕ, 1 ≤ n → swing n ≤ C*n*((n:ℝ)+1)^b) :
    BillBound b (1+2*(C/(1-b))) := by
  have hpos := sub_pos.mpr hb'
  have hk := div_nonneg hC hpos.le
  intro n hn
  have hn' : 1 ≤ n := by omega
  refine (cap hk hb hb'.le hn' ?_).trans (roof_bill hk hb hb'.le n hn')
  intro m hm
  rw [mul_div_cancel₀ C hpos.ne']
  exact h m (hn'.trans hm)

end TailGate

#print axioms TailGate.cap
#print axioms TailGate.roof_bill
#print axioms TailGate.bill_of_swing
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

def gap (N k : ℕ) : ℕ := (N/k) * (k*(N/k+1)-N)

def term (N k : ℕ) : ℝ := (μ k:ℝ)*Real.log k*gap N k

theorem div_pair {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    k*(N/k) ≤ N ∧ N < k*(N/k+1) := by
  have h := Nat.mod_lt N hk
  have he := Nat.div_add_mod N k
  rw [mul_add,mul_one]
  omega

theorem gap_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) : gap N k ≤ N := by
  have h := (div_pair hk N).1
  unfold gap
  refine le_trans (Nat.mul_le_mul_left _ (show k*(N/k+1)-N ≤ k by
    rw [mul_add,mul_one]
    omega)) (Nat.div_mul_le_self N k)

theorem gap_sum (x y : ℝ) (m : ℕ) :
    (∑ j ∈ Icc 1 m, (2*x*j-y)) = m*(x*((m:ℝ)+1)-y) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n),ih,Nat.cast_succ]
    ring

theorem term_eq {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    term N k =
       ∑ j ∈ Icc 1 (N/k), (μ k:ℝ)*Real.log k*(2*(↑(k*j:ℕ):ℝ)-N) := by
  rw [term,gap,Nat.cast_mul,Nat.cast_sub (div_pair hk N).2.le,Nat.cast_mul,
    Nat.cast_succ,← mul_sum,← gap_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul]
  ring

theorem von_sum (n : ℕ) :
    (∑ k ∈ n.divisors, (μ k:ℝ)*Real.log k) = -vonMangoldt n :=
  sum_moebius_mul_log_eq

theorem bill_eq' (N : ℕ) :
    bill N = ∑ n ∈ Icc 1 N, ((N:ℝ)-n)*vonMangoldt n := by
  have ht := trim N (fun n => ((N:ℝ)-n)*vonMangoldt n) (by simp)
  rw [sum_range_succ] at ht
  simpa only [bill,sub_self,zero_mul,add_zero] using ht

theorem swing_sum (N : ℕ) : (∑ k ∈ Icc 1 N, term N k) = swing N := by
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 (N/k),
            (μ k:ℝ)*Real.log k*(2*(↑(k*j:ℕ):ℝ)-N) :=
      sum_congr rfl fun k hk => term_eq (mem_Icc.mp hk).1 N
    _ = _ := by
      rw [exchange N (fun k n => (μ k:ℝ)*Real.log k*(2*(n:ℝ)-N)),swing,
        total_eq,bill_eq',mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_mul,von_sum]
      ring

end TailGate

#print axioms TailGate.div_pair
#print axioms TailGate.gap_le
#print axioms TailGate.gap_sum
#print axioms TailGate.term_eq
#print axioms TailGate.von_sum
#print axioms TailGate.bill_eq'
#print axioms TailGate.swing_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

def low (N : ℕ) : ℝ := ∑ k ∈ Icc 1 (Nat.sqrt N), term N k

def high (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N \ Icc 1 (Nat.sqrt N), term N k

theorem split_swing (N : ℕ) : high N + low N = swing N := by
  rw [high,low,sum_sdiff (Icc_subset_Icc le_rfl (Nat.sqrt_le_self N)),swing_sum]

theorem small_term {N k : ℕ} (hk : 1 ≤ k) (hn : k ≤ N) :
    |term N k| ≤ Real.log (N+1) * N := by
  have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hm : |(μ k:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
  have he : Real.log k ≤ Real.log ((N:ℝ)+1) :=
    Real.log_le_log (Nat.cast_pos.mpr hk)
      ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  rw [term,abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (gap N k))]
  exact mul_le_mul ((mul_le_of_le_one_left hl hm).trans he)
    (Nat.cast_le.mpr (gap_le hk N)) (Nat.cast_nonneg _) (hl.trans he)

theorem low_base (N : ℕ) :
    |low N| ≤ ((N:ℝ)+1)^((1:ℝ)/2)*(Real.log (N+1)*N) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Icc 1 (Nat.sqrt N), Real.log ((N:ℝ)+1)*N := by
      refine sum_le_sum fun k hk => small_term (mem_Icc.mp hk).1
        ((mem_Icc.mp hk).2.trans (Nat.sqrt_le_self _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← Real.sqrt_eq_rpow]
      have hl : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by simp)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact (show (Nat.sqrt N:ℝ)^2 ≤ N by exact_mod_cast Nat.sqrt_le' N).trans
        (le_add_of_nonneg_right zero_le_one)

theorem low_bound {b : ℝ} (hb : 1/2 < b) (N : ℕ) :
    |low N| ≤ (1/(b-1/2))*N*((N:ℝ)+1)^b := by
  have ht := sub_pos.mpr hb
  have hh := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ (N:ℝ)+1) ht
  refine (low_base N).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N)) (by positivity)).trans (le_of_eq ?_)
  set x := (N:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  rw [Real.rpow_sub hx]
  field_simp

end TailGate

#print axioms TailGate.split_swing
#print axioms TailGate.small_term
#print axioms TailGate.low_base
#print axioms TailGate.low_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction PrimeGate PsiGate
open scoped ArithmeticFunction.Moebius

namespace TailGate

def Upper (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → a < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 1 ≤ N → high N ≤ C*N*((N:ℝ)+1)^a

theorem bills_of_upper {b : ℝ} (hb : 1/2 ≤ b) (hu : Upper b) :
    Bills b := by
  intro a ha ha'
  have hh := hb.trans_lt ha
  have he := sub_pos.mpr hh
  obtain ⟨C,hC,h⟩ := hu a ha ha'
  let K := C+1/(a-1/2)
  have hk : 0 ≤ K := by unfold K; positivity
  have h1 := sub_pos.mpr ha'
  refine ⟨1+2*(K/(1-a)),by positivity,bill_of_swing hk (by linarith) ha' ?_⟩
  intro n hn
  rw [← split_swing]
  unfold K
  linarith only [h n hn,(le_abs_self _).trans (low_bound hh n)]

theorem swing_power {a C K : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hk : 0 ≤ K) (hb : BillBound a C)
    (hf : ∀ n : ℕ, |(n:ℝ)-total n| ≤ K*((n:ℝ)+1)^a)
    {n : ℕ} (hn : 1 ≤ n) : swing n ≤ (2*C+K)*n*((n:ℝ)+1)^a := by
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    simp [swing,bill,total,Finset.sum_range_succ]
    positivity
  have he := Real.rpow_le_rpow (Nat.cast_nonneg n)
    (show (n:ℝ) ≤ n+1 by linarith) ha
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ C*n by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((abs_le.mp (hf n)).2) (Nat.cast_nonneg n)
  unfold swing
  linarith only [hb n h,h1,h2]

theorem upper_of_power {b : ℝ} (hb : 1/2 ≤ b) (hp : Power b) :
    Upper b := by
  intro a ha ha'
  have hh := hb.trans_lt ha
  have he := sub_pos.mpr hh
  obtain ⟨C,hC,h⟩ := bills_of_power hb hp a ha ha'
  obtain ⟨K,hK,hf⟩ := hp a ha
  refine ⟨2*C+K+1/(a-1/2),by positivity,fun n hn => ?_⟩
  have ht := swing_power (by linarith : 0 ≤ a) hC hK.le h hf hn
  have hl := (abs_le.mp (low_bound hh n)).1
  linarith only [split_swing n,ht,hl]

theorem right_iff_upper {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    RightFree b ↔ Upper b :=
  ⟨fun h => upper_of_power hb (power hb hb' h),
   fun h => right_of_bills hb hb' (bills_of_upper hb h)⟩

theorem W_iff_upper : W ↔ Upper (1/2) :=
  W_iff_RH.trans
    ⟨fun h => (right_iff_upper le_rfl (by norm_num)).mp (right_of_RH h),
     fun h => RH_of_right ((right_iff_upper le_rfl (by norm_num)).mpr h)⟩

theorem RH_of_upper (h : Upper (1/2)) : RiemannHypothesis :=
  RH_of_W (W_iff_upper.mpr h)

#check high
#check Upper
#check W_iff_upper
#check RH_of_upper

end TailGate

#print axioms TailGate.bills_of_upper
#print axioms TailGate.swing_power
#print axioms TailGate.upper_of_power
#print axioms TailGate.right_iff_upper
#print axioms TailGate.W_iff_upper
#print axioms TailGate.RH_of_upper
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction DyadicCheck HarmGate

namespace SawGate

def saw (n k : ℕ) : ℝ := 1/2 - ((n:ℝ)/k - (↑(n/k:ℕ):ℝ))

def full (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (liouville k:ℝ) * saw n k

def harm (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (liouville k:ℝ) / k

theorem squares (n : ℕ) :
    (∑ i ∈ Icc 1 n, (squareCoeff i:ℝ)) = (Nat.sqrt n:ℝ) := by
  let s := (Icc 1 (Nat.sqrt n)).image (fun k => k*k)
  have hh (k : ℕ) : k ≤ Nat.sqrt n ↔ k*k ≤ n := by
    rw [← not_lt,Nat.sqrt_lt,not_lt]
  have hs : s ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.mul_pos hl hl, (hh k).mp hu⟩
  have he (i : ℕ) (hi : i ∈ Icc 1 n) (hn : i ∉ s) : (squareCoeff i:ℝ) = 0 := by
    have hz : squareCoeff i = 0 := by
      by_contra h
      obtain ⟨k,rfl⟩ := squareCoeff_support i h
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hk : 1 ≤ k := by
        by_contra! h0
        rw [show k = 0 by omega,zero_mul] at hl
        omega
      exact hn (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,(hh k).mpr hu⟩,rfl⟩)
    rw [hz,Int.cast_zero]
  have hi : Set.InjOn (fun k : ℕ => k*k) ↑(Icc 1 (Nat.sqrt n)) := by
    intro i _ j _ hij
    change i*i = j*j at hij
    nlinarith
  rw [← sum_subset hs he]
  unfold s
  rw [sum_image hi]
  calc
    _ = ∑ _k ∈ Icc 1 (Nat.sqrt n), (1:ℝ) := by
      refine sum_congr rfl fun k hk => ?_
      rw [squareCoeff_on_squares k (Nat.ne_of_gt (mem_Icc.mp hk).1),Int.cast_one]
    _ = _ := by simp [Nat.card_Icc]

theorem floor_sum (n : ℕ) :
    (∑ k ∈ Icc 1 n, (liouville k:ℝ) * (↑(n/k:ℕ):ℝ)) = (Nat.sqrt n:ℝ) := by
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ _j ∈ Icc 1 (n/k), (liouville k:ℝ) := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm]
    _ = _ := by
      rw [TailGate.exchange n (fun k _ => (liouville k:ℝ)),← squares]
      refine sum_congr rfl fun i _ => ?_
      rw [← liouville_divisors,Int.cast_sum]

end SawGate

#print axioms SawGate.squares
#print axioms SawGate.floor_sum
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction DyadicCheck HarmGate

namespace SawGate

theorem full_eq (n : ℕ) :
    full n = partialL n / 2 - n * harm n + Nat.sqrt n := by
  rw [full,partialL,harm,← floor_sum,mul_sum,Finset.sum_div,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold saw
  ring

theorem harm_step (n : ℕ) : harm (n+1) =
    harm n + (liouville (n+1):ℝ) / ((n:ℝ)+1) := by
  rw [harm,sum_Icc_succ_top (Nat.succ_pos n),harm,Nat.cast_succ]

theorem harm_eq (n : ℕ) : harm n = means liouvilleSeq 0 n := by
  induction n with
  | zero => simp [harm,means,weight]
  | succ n ih =>
    rw [harm_step,ih,liouville_succ]
    simp [means,weight,baseRow,rows,sum_range_succ]

def prev (n : ℕ) : ℝ := harm n - partialL n / n

theorem scale (n : ℕ) : n * prev n = n * harm n - partialL n := by
  cases n with
  | zero => simp [partialL_zero]
  | succ n =>
    rw [prev,mul_sub,mul_div_cancel₀ _ (by positivity : (n.succ:ℝ) ≠ 0)]

theorem average (n : ℕ) : ((n:ℝ)+1)*prev (n+1) = n * prev n + harm n := by
  rw [← Nat.cast_succ,scale,scale,harm_step,partialL_succ,Nat.cast_succ,mul_add,
    mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  ring

def drift (n : ℕ) : ℝ := (Nat.sqrt n:ℝ)/n

def datum (n : ℕ) : ℝ := full n / n

theorem center (n : ℕ) : harm n + prev n = 2*(drift n - datum n) := by
  cases n with
  | zero => simp [harm,prev,datum,drift]
  | succ n =>
    rw [prev,datum,full_eq,drift]
    field_simp
    ring

end SawGate

#print axioms SawGate.full_eq
#print axioms SawGate.harm_step
#print axioms SawGate.harm_eq
#print axioms SawGate.scale
#print axioms SawGate.average
#print axioms SawGate.center
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction DyadicCheck HarmGate

namespace SawGate

def store (c : ℝ) (n : ℕ) : ℝ := n * (prev n - c)^2

theorem increment {t x y z : ℝ} (ht : 1 ≤ t) (hz : (t+1)*z = t*y+x) :
    (t+1)*z^2-t*y^2 ≤ x*y+(x^2-y^2)/2 := by
  have he : (t+1)*(x*y+(x^2-y^2)/2-((t+1)*z^2-t*y^2)) =
      (t-1)*(x-y)^2/2 := by
    linear_combination -((t+1)*z+t*y+x) * hz
  have h := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (x-y))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by rw [he]; exact div_nonneg h (by norm_num)) (by linarith : 0 < t+1))

theorem increment_bound (c : ℝ) (n : ℕ) :
    store c (n+1)-store c n ≤ (harm n-c)*(prev n-c)+
       ((harm n-c)^2-(prev n-c)^2)/2 := by
  rcases eq_or_ne n 0 with rfl|hn
  · have h : prev 1 = harm 0 := by simpa using average 0
    rw [store,store,h,show prev 0 = harm 0 by simp [prev]]
    simp only [Nat.cast_zero]
    exact le_of_eq (by ring)
  rw [store,store,Nat.cast_succ]
  exact increment (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : 1 ≤ (n:ℝ))
    (by linarith only [average n] :
     ((n:ℝ)+1)*(prev (n+1)-c) = n*(prev n-c)+(harm n-c))

theorem both (c : ℝ) (n : ℕ) :
    (harm n-c)^2+3*(store c (n+1)-store c n) ≤
        24*((datum n+c)^2+(drift n)^2) ∧
    (datum n+c)^2+2*(store c (n+1)-store c n) ≤
        6*(harm n-c)^2+2*(drift n)^2 := by
  let x := harm n-c
  let y := prev n-c
  let u := datum n+c
  let d := drift n
  have hi : store c (n+1)-store c n ≤ x*y+(x^2-y^2)/2 := increment_bound c n
  have hc : x+y = 2*(d-u) := by unfold x y d u; linarith only [center n]
  have h1 : (x+y)^2 ≤ 8*(u^2+d^2) := by
    rw [hc]
    linarith only [sq_nonneg (u+d)]
  have h2 : u^2 ≤ 2*d^2+(x+y)^2/2 := by
    rw [hc]
    linarith only [sq_nonneg (2*d-u)]
  constructor
  · change x^2+3*(store c (n+1)-store c n) ≤ 24*(u^2+d^2)
    linarith only [hi,h1,sq_nonneg (x+3*y)]
  · change u^2+2*(store c (n+1)-store c n) ≤ 6*x^2+2*d^2
    linarith only [hi,h2,sq_nonneg (3*x-y)]

end SawGate

#print axioms SawGate.increment
#print axioms SawGate.increment_bound
#print axioms SawGate.both
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction DyadicCheck HarmGate

namespace SawGate

def loss (N : ℕ) (c : ℝ) := ∑ n ∈ range N, (datum n+c)^2

def cost (N : ℕ) := ∑ n ∈ range N, (drift n)^2

theorem compare (N : ℕ) (c : ℝ) :
    variance liouvilleSeq N c ≤ 24*(loss N c+cost N) ∧
    loss N c ≤ 6*variance liouvilleSeq N c+2*cost N := by
  have h1 := sum_le_sum (s := range N) fun n _ => (both c n).1
  have h2 := sum_le_sum (s := range N) fun n _ => (both c n).2
  simp only [sum_add_distrib,← mul_sum,sum_range_sub (store c),harm_eq] at h1 h2
  have hs : 0 ≤ store c N := by unfold store; positivity
  have h0 : store c 0 = 0 := by simp [store]
  unfold variance loss cost
  constructor <;> linarith only [h1,h2,hs,h0]

theorem drift_bound (n : ℕ) : (drift n)^2 ≤ 1/(n:ℝ) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [drift]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h : (Nat.sqrt n:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  rw [drift,div_pow]
  calc
    _ ≤ (n:ℝ)/(n:ℝ)^2 := by gcongr
    _ = _ := by field_simp

theorem cost_bound {a : ℝ} (ha : 1/2 < a) :
    ∀ᶠ N : ℕ in atTop, cost N ≤ (N:ℝ)^(2*a-1) := by
  let p := a-1/2
  have hp : 0 < p := by unfold p; linarith
  let f (k : ℕ) := 1/(k:ℝ)^(1+p)
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (∑' k, f k)),eventually_ge_atTop 1]
    with N hN hn
  change (∑' k, f k) ≤ (N:ℝ)^p at hN
  have h0 : (0:ℝ) < N := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ n ∈ range N, (N:ℝ)^p * f n := by
      refine sum_le_sum fun n h => (drift_bound n).trans ?_
      rcases eq_or_ne n 0 with rfl|he
      · simp only [Nat.cast_zero,div_zero]
        unfold f
        positivity
      have hx : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
      have hl := Real.rpow_le_rpow hx.le
        (Nat.cast_le.mpr (mem_range.mp h).le : (n:ℝ) ≤ N) hp.le
      refine le_trans (b := (n:ℝ)^p*f n) ?_
        (mul_le_mul_of_nonneg_right hl (by unfold f; positivity))
      unfold f
      rw [Real.rpow_add hx,Real.rpow_one]
      exact le_of_eq (by field_simp)
    _ ≤ (N:ℝ)^p*(N:ℝ)^p := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hs.sum_le_tsum _ (fun k _ => by unfold f; positivity)).trans hN) (by positivity)
    _ = _ := by rw [← Real.rpow_add h0,show p+p=2*a-1 by unfold p; ring]

end SawGate

#print axioms SawGate.compare
#print axioms SawGate.drift_bound
#print axioms SawGate.cost_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction DyadicCheck HarmGate

namespace SawGate

def small (F : ℕ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ c : ℝ, F N c ≤ (N:ℝ)^(2*a-1)

theorem transfer {F G : ℕ → ℝ → ℝ} {b u v : ℝ} (hb : 1/2 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : ∀ N c, F N c ≤ u*G N c+v*cost N)
    (hg : small G b) : small F b := by
  intro a ha L
  obtain ⟨p,hp,hpa⟩ := exists_between ha
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 2*(a-p))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((ht.eventually (eventually_ge_atTop (u+v))).and
     ((cost_bound (hb.trans_lt hp)).and (eventually_ge_atTop 1)))
  obtain ⟨N,hN,c,hc⟩ := hg p hp (max L M)
  obtain ⟨h1,h2,h3⟩ := hM N (le_of_max_le_right hN)
  change u+v ≤ (N:ℝ)^(2*(a-p)) at h1
  have h0 : (0:ℝ) < N := Nat.cast_pos.mpr h3
  refine ⟨N,le_of_max_le_left hN,c,(he N c).trans ?_⟩
  calc
    _ ≤ (u+v)*(N:ℝ)^(2*p-1) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hc hu) (mul_le_mul_of_nonneg_left h2 hv)
    _ ≤ (N:ℝ)^(2*(a-p))*(N:ℝ)^(2*p-1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by rw [← Real.rpow_add h0,show 2*(a-p)+(2*p-1)=2*a-1 by ring]

theorem fit_iff {b : ℝ} (hb : 1/2 ≤ b) : Fit b ↔ small loss b := by
  change small (variance liouvilleSeq) b ↔ _
  constructor
  · exact transfer hb (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 2)
      (fun N c => (compare N c).2)
  · exact transfer hb (by norm_num : (0:ℝ) ≤ 24) (by norm_num : (0:ℝ) ≤ 24)
      (fun N c => by rw [← mul_add]; exact (compare N c).1)

theorem right_iff_small {b : ℝ} (hb : 1/2 ≤ b) (hu : b < 1) :
    RightFree b ↔ small loss b :=
  ((RawGate.right_iff_square hb hu).trans (square_iff_fit b)).trans (fit_iff hb)

theorem W_iff_small : W ↔ small loss (1/2) := W_iff_fit.trans (fit_iff le_rfl)

theorem RH_of_small (h : small loss (1/2)) : RiemannHypothesis :=
  RH_of_W (W_iff_small.mpr h)

#check saw
#check full
#check compare
#check W_iff_small
#check RH_of_small

end SawGate

#print axioms SawGate.transfer
#print axioms SawGate.fit_iff
#print axioms SawGate.right_iff_small
#print axioms SawGate.W_iff_small
#print axioms SawGate.RH_of_small
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

namespace EndGate

def taper (n k : ℕ) : ℝ := max (3-2*(n:ℝ)/k) 0

def terminal (n : ℕ) := ∑ k ∈ Icc 1 n, taper n k * (liouville k:ℝ)

def entry (n k : ℕ) : ℝ := if k < n then taper n (k+1)-taper n k else 0

def w (n : ℕ) : ℝ := 1/((n:ℝ)*(n+1))

theorem taper_last {n : ℕ} (hn : 1 ≤ n) : taper n n = 1 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [taper,mul_div_cancel_right₀ _ hp.ne']
  norm_num

theorem entry_both (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ entry n k ∧ entry n k ≤ 2*n*w k := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hw : 0 ≤ 2*n*w k := by unfold w; positivity
  rw [entry]
  split
  · rw [taper,taper,Nat.cast_succ]
    have h : 3-2*(n:ℝ)/(k+1) = (3-2*(n:ℝ)/k)+2*n*w k := by
      unfold w
      field_simp
      ring
    rw [h]
    constructor
    · exact sub_nonneg.mpr (max_le_max (le_add_of_nonneg_right hw) le_rfl)
    · apply sub_le_iff_le_add'.mpr
      exact max_le (add_le_add (le_max_left _ _) le_rfl)
        (add_nonneg (le_max_right _ _) hw)
  · exact ⟨le_rfl,hw⟩

theorem extend {N n : ℕ} (hu : n ≤ N) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 N, entry n k * f k) =
      ∑ k ∈ Icc 1 (n-1), (taper n (k+1)-taper n k) * f k := by
  rw [← sum_subset (Icc_subset_Icc (le_refl 1) (show n-1 ≤ N by omega))
      (f := fun k => entry n k * f k) (by
        intro k h0 hk
        rw [mem_Icc] at h0 hk
        rw [entry,if_neg (by omega : ¬ k < n),zero_mul])]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  rw [entry,if_pos (by omega : k < n)]

theorem row_sum (n i : ℕ) :
    (∑ k ∈ Icc 1 i, (taper n (k+1)-taper n k)) = taper n (i+1)-taper n 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos i),ih]
    ring

theorem row_le {N n : ℕ} (hn : 1 ≤ n) (hu : n ≤ N) :
    (∑ k ∈ Icc 1 N, entry n k) ≤ 1 := by
  have h := extend hu (fun _ => 1)
  simp only [mul_one,row_sum,Nat.sub_add_cancel hn,taper_last hn] at h
  rw [h]
  exact sub_le_self _ (le_max_right _ _)

theorem terminal_eq {N n : ℕ} (hn : 1 ≤ n) (hu : n ≤ N) :
    terminal n = partialL n - ∑ k ∈ Icc 1 N, entry n k * partialL k := by
  have h := sum_Ioc_by_parts (taper n) (fun k => (liouville k:ℝ)) (show 0 < n from hn)
  have h0 : (liouville 0:ℝ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,taper_last hn,one_mul,
    sum_range_one,h0,mul_zero,sub_zero] at h
  rw [extend hu]
  simpa only [terminal,RawGate.partialL_range,Int.cast_sum] using h

end EndGate

#print axioms EndGate.taper_last
#print axioms EndGate.entry_both
#print axioms EndGate.extend
#print axioms EndGate.row_sum
#print axioms EndGate.row_le
#print axioms EndGate.terminal_eq
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

namespace EndGate

theorem segment_sum {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (∑ j ∈ range m, (2/d-4*j/(3*d^2))) =
        2*m/d - 2*m*((m:ℝ)-1)/(3*d^2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    field_simp
    ring

theorem segment_bound {d : ℕ} (hd : 3 ≤ d) :
    (∑ j ∈ range (d/2), 2/((d:ℝ)+j)) ≤ 31/32 := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    norm_num [sum_range_succ]
  let m := d/2
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 2*(m:ℝ) ≤ d := by exact_mod_cast (show 2*m ≤ d by unfold m; omega)
  have hm1 : (d:ℝ) ≤ 3*m := by exact_mod_cast (show d ≤ 3*m by unfold m; omega)
  have hm2 : (d:ℝ)+5 ≤ 5*m := by
    exact_mod_cast (show d+5 ≤ 5*m by unfold m; omega)
  calc
    _ ≤ ∑ j ∈ range m, (2/(d:ℝ)-4*j/(3*(d:ℝ)^2)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : (j:ℝ) ≤ m := Nat.cast_le.mpr (mem_range.mp hj).le
      have h0 : 0 ≤ (j:ℝ) := by positivity
      field_simp
      nlinarith only [mul_nonneg h0 (show 0 ≤ (d:ℝ)-2*j by linarith)]
    _ ≤ _ := by
      rw [segment_sum hp]
      have h1 : 2*(m:ℝ)/d ≤ 1 := (div_le_one hp).mpr hm
      have h2 : (2:ℝ)/45 ≤ 2*m*((m:ℝ)-1)/(3*(d:ℝ)^2) := by
        have hx : (d:ℝ)/3*(d/5:ℝ) ≤ m*((m:ℝ)-1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        field_simp
        linarith only [hx]
      linarith only [h1,h2]

end EndGate

#print axioms EndGate.segment_sum
#print axioms EndGate.segment_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

namespace EndGate

def band (k : ℕ) := (range ((k+2)/2)).image (fun j => k+1+j)

theorem outside {n k : ℕ} (hk : 1 ≤ k) (h : n ∉ band k) :
    entry n k = 0 := by
  by_cases hl : k < n
  · have hu : 3*(k+1) ≤ 2*n := by
      by_contra! hn
      exact h (mem_image.mpr ⟨n-(k+1),mem_range.mpr (by omega),by omega⟩)
    have he : taper n (k+1) = 0 := by
      rw [taper,max_eq_right]
      apply sub_nonpos.mpr
      apply (le_div_iff₀ (by positivity : (0:ℝ) < ↑(k+1:ℕ))).mpr
      exact_mod_cast hu
    have hp := (entry_both n hk).1
    rw [entry,if_pos hl,he] at hp ⊢
    exact le_antisymm (sub_nonpos.mpr (le_max_right _ _)) hp
  · rw [entry,if_neg hl]

theorem entry_weight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w n * entry n k ≤ 2/((n:ℝ)+1) * w k := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left (entry_both n hk).2
    (by unfold w; positivity : 0 ≤ w n)).trans (le_of_eq ?_)
  rw [← mul_assoc]
  congr 1
  unfold w
  field_simp

theorem column (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Icc 1 N, w n * entry n k) ≤ (31/32)*w k := by
  let S := Icc 1 N
  calc
    _ = ∑ n ∈ S ∩ band k, w n * entry n k := by
      refine (sum_subset inter_subset_left ?_).symm
      intro n hn he
      rw [outside hk (fun h => he (mem_inter.mpr ⟨hn,h⟩)),mul_zero]
    _ ≤ ∑ n ∈ band k, w n * entry n k := by
      refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
      exact fun n _ _ => mul_nonneg (by unfold w; positivity) (entry_both n hk).1
    _ ≤ (∑ j ∈ range ((k+2)/2), 2/((↑(k+2:ℕ):ℝ)+j)) * w k := by
      have hi : Function.Injective (fun j : ℕ => k+1+j) := fun _ _ he => Nat.add_left_cancel he
      rw [band,sum_image hi.injOn,sum_mul]
      refine sum_le_sum fun j _ => ?_
      refine (entry_weight (show 1 ≤ k+1+j by omega) hk).trans (le_of_eq ?_)
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (segment_bound (by omega : 3 ≤ k+2))
      (by unfold w; positivity)

end EndGate

#print axioms EndGate.outside
#print axioms EndGate.entry_weight
#print axioms EndGate.column
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

namespace EndGate

def act (z : ℕ → ℝ) (N n : ℕ) := ∑ k ∈ Icc 1 N, entry n k * z k

def normSq (z : ℕ → ℝ) (N : ℕ) := ∑ k ∈ Icc 1 N, w k * (z k)^2

theorem avg_square (z : ℕ → ℝ) {n N : ℕ} (hn : 1 ≤ n) (hu : n ≤ N) :
    (act z N n)^2 ≤ ∑ k ∈ Icc 1 N, entry n k * (z k)^2 := by
  let c := act z N n
  have h : ∑ k ∈ Icc 1 N, 2*c*(entry n k*z k) ≤
      ∑ k ∈ Icc 1 N, (entry n k*(z k)^2+c^2*entry n k) := by
    refine sum_le_sum fun k hk => ?_
    linarith only [mul_nonneg (entry_both n (mem_Icc.mp hk).1).1 (sq_nonneg (z k-c))]
  rw [← mul_sum,sum_add_distrib,← mul_sum,← act] at h
  have he := mul_le_mul_of_nonneg_left (row_le hn hu) (sq_nonneg c)
  change c^2 ≤ _
  change 2*c*c ≤ _ at h
  linarith only [h,he]

theorem contraction (z : ℕ → ℝ) (N : ℕ) :
    normSq (act z N) N ≤ 31/32 * normSq z N := by
  unfold normSq
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N, w n * entry n k * (z k)^2 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (avg_square z hl hu) (by unfold w; positivity)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (column N (mem_Icc.mp hk).1) (sq_nonneg _)

def side (t x : ℝ) := |x|+t*x

theorem action_side (t : ℝ) (N n : ℕ) :
    side t (act partialL N n) ≤ act (fun k => side t (partialL k)) N n := by
  unfold act side
  simp only [mul_add,sum_add_distrib,mul_sum]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul,abs_of_nonneg (entry_both n (mem_Icc.mp hk).1).1]
  · exact sum_congr rfl fun k _ => by ring

theorem sum_side (t x y : ℝ) : side t (x+y) ≤ side t x + side t y := by
  unfold side
  linarith only [abs_add_le x y]

end EndGate

#print axioms EndGate.avg_square
#print axioms EndGate.contraction
#print axioms EndGate.action_side
#print axioms EndGate.sum_side
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

namespace EndGate

def src (t : ℝ) (k : ℕ) := side t (partialL k)
def out (t : ℝ) (k : ℕ) := side t (terminal k)

theorem source_eq (t : ℝ) (N : ℕ) :
    normSq (src t) (N-1) = RawGate.energy t N := by
  rw [normSq,RawGate.energy]
  refine sum_congr rfl fun n _ => ?_
  unfold w src side
  ring

theorem sq_sum {f g h : ℕ → ℝ} {a b c : ℝ} {N : ℕ}
    (hf : ∀ n ∈ Icc 1 N, a*(f n)^2 ≤ b*(g n)^2+c*(h n)^2) :
    a*normSq f N ≤ b*normSq g N+c*normSq h N := by
  unfold normSq
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  linarith only [mul_le_mul_of_nonneg_left (hf n hn) (by unfold w; positivity : 0 ≤ w n)]

theorem recover {t : ℝ} (ht : |t| ≤ 1) (N : ℕ) :
    normSq (src t) N ≤ 4096*normSq (out t) N := by
  have hh : 63*normSq (src t) N ≤
      4032*normSq (out t) N+64*normSq (act (src t) N) N := by
    refine sq_sum fun n hn => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have he : partialL n = terminal n + act partialL N n := by
      rw [terminal_eq hl hu,act,sub_add_cancel]
    have ha : src t n ≤ out t n + act (src t) N n := by
      rw [src,he]
      exact (sum_side _ _ _).trans (add_le_add le_rfl (action_side t N n))
    have hs : 0 ≤ src t n := side_nonneg ht
    linarith only [pow_le_pow_left₀ hs ha 2,sq_nonneg (63*out t n-act (src t) N n)]
  have h0 : 0 ≤ normSq (out t) N :=
    sum_nonneg fun i _ => mul_nonneg (by unfold w; positivity) (sq_nonneg _)
  linarith only [hh,contraction (src t) N,h0]

theorem forward (N : ℕ) :
    normSq (out 0) N ≤ 4*normSq (src 0) N := by
  have hh : 1*normSq (out 0) N ≤
      2*normSq (src 0) N+2*normSq (act (src 0) N) N := by
    refine sq_sum fun n hn => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have ha : out 0 n ≤ src 0 n + act (src 0) N n := by
      have h := action_side 0 N n
      change side 0 _ ≤ act (src 0) N n at h
      rw [out,terminal_eq hl hu,← act]
      simp only [side,zero_mul,add_zero] at h ⊢
      have h0 : |partialL n| ≤ src 0 n := by simp [src,side]
      exact (abs_sub _ _).trans (add_le_add h0 h)
    have hs : 0 ≤ out 0 n := side_nonneg (by norm_num : |(0:ℝ)| ≤ 1)
    linarith only [pow_le_pow_left₀ hs ha 2,sq_nonneg (src 0 n-act (src 0) N n)]
  have h0 : 0 ≤ normSq (src 0) N :=
    sum_nonneg fun i _ => mul_nonneg (by unfold w; positivity) (sq_nonneg _)
  linarith only [hh,contraction (src 0) N,h0]

end EndGate

#print axioms EndGate.source_eq
#print axioms EndGate.sq_sum
#print axioms EndGate.recover
#print axioms EndGate.forward
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

namespace EndGate

theorem saw_eq {n k : ℕ} (hk : 1 ≤ k) (hu : k ≤ n) :
    taper n k = if 2*n < 3*k then 2 * SawGate.saw n k else 0 := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [taper]
  split
  next h =>
    have hr : 2*(n:ℝ) ≤ 3*k := by exact_mod_cast h.le
    have hl : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hh : ¬ 2 ≤ n/k := by rw [Nat.le_div_iff_mul_le hk]; omega
    rw [max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hr)),SawGate.saw,
      show n/k = 1 by omega,Nat.cast_one]
    ring
  next h =>
    rw [max_eq_right]
    exact sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by exact_mod_cast le_of_not_gt h))

def Sparse (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ t : ℝ, |t| ≤ 1 ∧ normSq (out t) (N-1) ≤ (N:ℝ)^(2*a-1)

theorem absorb {p a : ℝ} (h : p < a) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^(2*p-1) ≤ (N:ℝ)^(2*a-1) := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 2*(a-p))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with N hN hn
  change C ≤ (N:ℝ)^(2*(a-p)) at hN
  have h0 : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (N:ℝ)^(2*p-1))).trans ?_
  rw [← Real.rpow_add h0,show 2*(a-p)+(2*p-1)=2*a-1 by ring]

theorem energy_of_sparse {b : ℝ} (h : Sparse b) : RawGate.SparseEnergy b := by
  intro a ha L
  obtain ⟨p,hp,hu⟩ := exists_between ha
  obtain ⟨M,hM⟩ := eventually_atTop.1 (absorb hu 4096)
  obtain ⟨N,hN,t,ht,he⟩ := h p hp (max L M)
  refine ⟨N,le_of_max_le_left hN,t,ht,?_⟩
  rw [← source_eq]
  exact (recover ht (N-1)).trans ((mul_le_mul_of_nonneg_left he (by norm_num :
    (0:ℝ) ≤ 4096)).trans (hM N (le_of_max_le_right hN)))

theorem sparse_of_square {b : ℝ} (h : RawGate.SparseSquare b) : Sparse b := by
  intro a ha L
  obtain ⟨p,hp,hu⟩ := exists_between ha
  obtain ⟨M,hM⟩ := eventually_atTop.1 (absorb hu 4)
  obtain ⟨N,hN,he⟩ := h p hp (max L M)
  refine ⟨N,le_of_max_le_left hN,0,by norm_num,?_⟩
  rw [← source_eq] at he
  exact (forward (N-1)).trans ((mul_le_mul_of_nonneg_left he (by norm_num :
    (0:ℝ) ≤ 4)).trans (hM N (le_of_max_le_right hN)))

theorem right_iff_sparse {b : ℝ} (hb : 1/2 ≤ b) (hu : b < 1) :
    RightFree b ↔ Sparse b :=
  ⟨fun h => sparse_of_square ((RawGate.right_iff_square hb hu).mp h),
    fun h => RawGate.right_of_energy hb (energy_of_sparse h)⟩

theorem W_iff_sparse : W ↔ Sparse (1/2) :=
  ⟨fun h => sparse_of_square (RawGate.W_iff_square.mp h),
    fun h => RawGate.W_iff_energy.mpr (energy_of_sparse h)⟩

theorem RH_of_sparse (h : Sparse (1/2)) : RiemannHypothesis :=
  RH_of_W (W_iff_sparse.mpr h)

#check terminal
#check saw_eq
#check column
#check W_iff_sparse
#check RH_of_sparse

end EndGate

#print axioms EndGate.saw_eq
#print axioms EndGate.absorb
#print axioms EndGate.energy_of_sparse
#print axioms EndGate.sparse_of_square
#print axioms EndGate.right_iff_sparse
#print axioms EndGate.W_iff_sparse
#print axioms EndGate.RH_of_sparse
end RoundTwo
end
