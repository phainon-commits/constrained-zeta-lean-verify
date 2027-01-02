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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Algebra.BigOperators.Module
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Order.Floor.Semifield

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
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

def average (a : ℕ → ℤ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 N, (a k : ℝ) * f (N/k) / (k : ℝ)

def row (N : ℕ) : ℝ := average (fun _ => 1) sampleM N

def total (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N, (row (N/k))^2

theorem row_eq (N : ℕ) : row N =
    ∑ k ∈ Icc 1 N, sampleM (N/k) / (k:ℝ) := by
  simp only [row,average,Int.cast_one,one_mul]

theorem row_zero : row 0 = 0 := by simp [row_eq]

theorem row_extend {n N : ℕ} (hn : n ≤ N) :
    row n = ∑ k ∈ Icc 1 N, sampleM (n/k) / (k:ℝ) := by
  rw [row_eq]
  refine sum_subset (Icc_subset_Icc le_rfl hn) fun k hk hh => ?_
  obtain ⟨h1,_⟩ := mem_Icc.mp hk
  have h : n < k := by rw [mem_Icc] at hh; omega
  rw [Nat.div_eq_of_lt h,sample_zero,zero_div]

theorem recover (N : ℕ) : sampleM N = average (fun n => μ n) row N := by
  rcases eq_or_ne N 0 with rfl|hn
  · simp [average,sample_zero]
  have hs : 1 ≤ N := Nat.pos_of_ne_zero hn
  let F := fun k : ℕ => sampleM (N/k)/(k:ℝ)
  have hz (k : ℕ) (h : N < k) : F k = 0 := by
    unfold F
    rw [Nat.div_eq_of_lt h,sample_zero,zero_div]
  have hh := FlatRate.weighted_sum μ (ζ : ArithmeticFunction ℤ) N hz
  rw [moebius_mul_coe_zeta] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hs⟩)]
    · simp [F]
    · intro k _ hk
      simp [ArithmeticFunction.one_apply_ne hk]
  · unfold average
    refine sum_congr rfl fun a _ => ?_
    rw [row_extend (Nat.div_le_self N a),mul_sum,sum_div]
    refine sum_congr rfl fun b hb => ?_
    have h : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hb).1
    unfold F
    rw [natCoe_apply,zeta_apply_ne h,Nat.cast_one,Int.cast_one,mul_one,
      Nat.div_div_eq_div_mul,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

end FareyGate

#print axioms FareyGate.row_eq
#print axioms FareyGate.row_zero
#print axioms FareyGate.row_extend
#print axioms FareyGate.recover
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

def power (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, |f N| ≤ K*((N:ℝ)+1)^a

def budget (b : ℝ) : Prop :=
  ∀ a : ℝ, b < a → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, total N ≤ (K*((N:ℝ)+1)^a)^2

theorem at_div {f : ℕ → ℝ} {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hf : ∀ N : ℕ, |f N| ≤ K*((N:ℝ)+1)^a) {k N : ℕ} (hk : k ∈ Icc 1 N) :
    |f (N/k)| ≤ K*2^a*((N:ℝ)+1)^a / (k:ℝ)^a := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hl
  have hh : ((N/k : ℕ):ℝ)*(k:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N k
  have hd : ((N/k : ℕ):ℝ)+1 ≤ 2*((N:ℝ)+1)/(k:ℝ) := by
    rw [le_div_iff₀ hp]
    linarith [show (k:ℝ) ≤ N by exact_mod_cast hu]
  refine (hf (N/k)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd ha.le) hK.le).trans ?_
  rw [Real.div_rpow (by positivity) hp.le,Real.mul_rpow (by norm_num) (by positivity)]
  exact le_of_eq (by ring)

theorem average_bound {f : ℕ → ℝ} {b : ℝ} (hb : 1/2 ≤ b) (h : power f b)
    {c : ℕ → ℤ} (hc : ∀ n, |(c n : ℝ)| ≤ 1) : power (average c f) b := by
  intro a ha
  have h0 : 0 < a := by linarith
  obtain ⟨K,hK,hf⟩ := h a ha
  let g (k : ℕ) := 1/(k:ℝ)^(a+1)
  have hs : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hg : ∀ k, 0 ≤ g k := fun k => by unfold g; positivity
  have ht : 0 ≤ ∑' k, g k := tsum_nonneg hg
  refine ⟨K * 2^a * (1+∑' k, g k),by positivity,?_⟩
  intro N
  let C := K*2^a*((N:ℝ)+1)^a
  have hC : 0 ≤ C := by unfold C; positivity
  unfold average
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Icc 1 N, C * g k := by
      refine sum_le_sum fun k hk => ?_
      have hx : (0:ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
      rw [abs_div,abs_mul,abs_of_pos hx]
      have hf' : |f (N/k)| ≤ C / (k:ℝ)^a := at_div h0 hK hf hk
      refine (div_le_div_of_nonneg_right (mul_le_mul (hc k) hf'
        (abs_nonneg _) zero_le_one) hx.le).trans ?_
      unfold g
      rw [Real.rpow_add_one hx.ne',one_mul,div_div]
      exact le_of_eq (by ring)
    _ ≤ C * (1+∑' k, g k) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun k _ => hg k)).trans
        (le_add_of_nonneg_left zero_le_one)) hC
    _ = _ := by unfold C; ring

end FareyGate

#print axioms FareyGate.at_div
#print axioms FareyGate.average_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

theorem budget_of_row {b : ℝ} (hb : 1/2 ≤ b) (h : power row b) : budget b := by
  intro a ha
  have h0 : 0 < a := by linarith
  obtain ⟨K,hK,hf⟩ := h a ha
  let g (k : ℕ) := 1/(k:ℝ)^(a+a)
  have hs : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hg : ∀ k, 0 ≤ g k := fun k => by unfold g; positivity
  have ht : 0 ≤ ∑' k, g k := tsum_nonneg hg
  refine ⟨K * 2^a * (1+∑' k, g k),by positivity,?_⟩
  intro N
  let C := K*2^a*((N:ℝ)+1)^a
  unfold total
  calc
    _ ≤ ∑ k ∈ Icc 1 N, C^2 * g k := by
      refine sum_le_sum fun k hk => ?_
      have hx : (0:ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
      have hf' : |row (N/k)| ≤ C / (k:ℝ)^a := at_div h0 hK hf hk
      have hh := pow_le_pow_left₀ (abs_nonneg _) hf' 2
      rw [sq_abs,div_pow] at hh
      unfold g
      rw [Real.rpow_add hx,← sq,mul_one_div]
      exact hh
    _ ≤ C^2 * (1+∑' k, g k)^2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun k _ => hg k)).trans
        (by nlinarith [sq_nonneg (∑' k, g k)])) (sq_nonneg _)
    _ = _ := by unfold C; ring

theorem row_of_budget {b : ℝ} (h : budget b) : power row b := by
  intro a ha
  obtain ⟨K,hK,hf⟩ := h a ha
  refine ⟨K,hK,?_⟩
  intro N
  rcases eq_or_ne N 0 with rfl | hn
  · rw [row_zero,abs_zero]
    positivity
  have he : (row N)^2 ≤ total N := by
    have h1 : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl,Nat.pos_of_ne_zero hn⟩
    simpa only [Nat.div_one,total] using
      (single_le_sum (f := fun k => (row (N/k))^2) (fun k _ => sq_nonneg _) h1)
  have hsum := he.trans (hf N)
  have hp : 0 ≤ K*((N:ℝ)+1)^a := by positivity
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hsum) hp

end FareyGate

#print axioms FareyGate.budget_of_row
#print axioms FareyGate.row_of_budget
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

theorem row_of_mertens {b : ℝ} (hb : 1/2 ≤ b)
    (h : PrefixPower (fun n => μ n) b) : power row b :=
  average_bound (f := sampleM) (c := fun _ => 1) hb h (by intro n; norm_num)

theorem mertens_of_row {b : ℝ} (hb : 1/2 ≤ b) (h : power row b) :
    PrefixPower (fun n => μ n) b := by
  have hc (k : ℕ) : |(μ k:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
  have hr := average_bound (c := fun k => μ k) hb h hc
  have hfun : average (fun k => μ k) row = sampleM := funext fun k => (recover k).symm
  rw [hfun] at hr
  exact hr

theorem right_iff_budget {b : ℝ} (hb : 1/2 ≤ b) (h1 : b < 1) :
    RightFree b ↔ budget b :=
  ⟨fun hr => budget_of_row hb (row_of_mertens hb ((right_iff_mertens hb h1).mp hr)),
   fun h => right_of_mertens hb (mertens_of_row hb (row_of_budget h))⟩

theorem criterion : budget (1/2) ↔ RiemannHypothesis :=
  ⟨fun h => RH_of_right ((right_iff_budget le_rfl (by norm_num)).mpr h),
   fun hr => (right_iff_budget le_rfl (by norm_num)).mp (right_of_RH hr)⟩

theorem W_iff_budget : W ↔ budget (1/2) := W_iff_RH.trans criterion.symm

#check row
#check total
#check budget
#check criterion
#check W_iff_budget

end FareyGate

#print axioms FareyGate.row_of_mertens
#print axioms FareyGate.mertens_of_row
#print axioms FareyGate.right_iff_budget
#print axioms FareyGate.criterion
#print axioms FareyGate.W_iff_budget
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

theorem quotient {n N : ℕ} (hn : 0 < n) (h : n*n ≤ N) : N/(N/n) = n := by
  have hl : n ≤ N/n := (Nat.le_div_iff_mul_le hn).mpr h
  have hp : 0 < N/n := hn.trans_le hl
  have he := Nat.div_add_mod N n
  have hu := Nat.mod_lt N hn
  refine Nat.le_antisymm (Nat.le_of_lt_succ ?_) ((Nat.le_div_iff_mul_le hp).mpr ?_)
  · rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
    omega
  · omega

theorem sum_extended {N U : ℕ} (h : N ≤ U) :
    total N = ∑ k ∈ Icc 1 U, (row (N/k))^2 := by
  unfold total
  refine sum_subset (Icc_subset_Icc le_rfl h) fun k hk hh => ?_
  obtain ⟨h1,_⟩ := mem_Icc.mp hk
  have hu : N < k := by rw [mem_Icc] at hh; omega
  rw [Nat.div_eq_of_lt hu,row_zero]
  norm_num

theorem subsum {x N : ℕ} (hx : x*x ≤ N) {d : ℕ} (hd : 1 ≤ d) :
    (∑ n ∈ Icc 1 x, (row (n/d))^2) ≤ total N := by
  let f (n : ℕ) := (N/n)*d
  have hn (n : ℕ) (h : n ∈ Icc 1 x) : n*n ≤ N :=
    (Nat.mul_self_le_mul_self (mem_Icc.mp h).2).trans hx
  have hr (n : ℕ) (h : n ∈ Icc 1 x) : N/(N/n) = n :=
    quotient (mem_Icc.mp h).1 (hn n h)
  have hi : Set.InjOn f (↑(Icc 1 x) : Set ℕ) := by
    intro i h j h' he
    have hh : N/i = N/j := Nat.eq_of_mul_eq_mul_right hd he
    exact (hr i h).symm.trans ((congrArg (fun u => N/u) hh).trans (hr j h'))
  have hs : (Icc 1 x).image f ⊆ Icc 1 (N*d) := by
    intro k hk
    obtain ⟨n,h,rfl⟩ := mem_image.mp hk
    have hn1 := (mem_Icc.mp h).1
    have hl : n ≤ N/n := (Nat.le_div_iff_mul_le hn1).mpr (hn n h)
    exact mem_Icc.mpr ⟨Nat.mul_pos (hn1.trans hl) hd, Nat.mul_le_mul_right d (Nat.div_le_self _ _)⟩
  rw [sum_extended (Nat.le_mul_of_pos_right N hd)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl fun n h => ?_
  unfold f
  rw [← Nat.div_div_eq_div_mul,hr n h]

theorem subsum_abs {x N : ℕ} (hx : x*x ≤ N) {d : ℕ} (hd : 1 ≤ d) :
    (∑ n ∈ Icc 1 x, |row (n/d)|)^2 ≤ (x:ℝ)*total N := by
  have h := sum_mul_sq_le_sq_mul_sq (Icc 1 x) (fun _ => (1:ℝ)) (fun n => |row (n/d)|)
  have he : (Icc 1 x).card = x := by rw [Nat.card_Icc];omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subsum hx hd) (Nat.cast_nonneg x : (0:ℝ) ≤ x))
  simpa only [one_mul,one_pow,sum_const,he,nsmul_eq_mul,mul_one,sq_abs] using h

end FareyGate

#print axioms FareyGate.quotient
#print axioms FareyGate.sum_extended
#print axioms FareyGate.subsum
#print axioms FareyGate.subsum_abs
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

def harmonic (x : ℕ) : ℝ := ∑ d ∈ Icc 1 x, 1/(d:ℝ)

theorem sample_le {n x : ℕ} (hn : n ≤ x) :
    |sampleM n| ≤ ∑ d ∈ Icc 1 x, |row (n/d)| / (d:ℝ) := by
  rw [recover,average]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hn)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun d _ => ?_
  have hd : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ (d:ℝ))]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans_eq
    (one_mul _)) (Nat.cast_nonneg _)

theorem pile_compare {x N : ℕ} (hx : x*x ≤ N)
    {U : ℝ} (hu : 0 ≤ U) (hw : (x:ℝ)*total N ≤ U^2) :
    ShortGate.pile x ≤ U * harmonic x := by
  calc
    _ ≤ ∑ n ∈ Icc 1 x, |sampleM n| := by
      unfold ShortGate.pile
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le x 1))
        (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ n ∈ Icc 1 x, ∑ d ∈ Icc 1 x, |row (n/d)| / (d:ℝ) :=
      sum_le_sum fun n hn => sample_le (mem_Icc.mp hn).2
    _ ≤ _ := by
      rw [sum_comm,harmonic,mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_div,mul_one_div]
      exact div_le_div_of_nonneg_right
        (le_of_sq_le_sq ((subsum_abs hx (mem_Icc.mp hd).1).trans hw) hu) (Nat.cast_nonneg _)

theorem harmonic_eventually {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℕ in atTop, harmonic x ≤ (x:ℝ)^e := by
  let p := e/2
  have hp : 0 < p := half_pos he
  let f (k : ℕ) := 1/(k:ℝ)^(1+p)
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (∑' k, f k)),eventually_ge_atTop 1]
    with N hN hn
  change (∑' k, f k) ≤ (N:ℝ)^p at hN
  have h0 : (0:ℝ) < N := Nat.cast_pos.mpr hn
  unfold harmonic
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N:ℝ)^p * f n := by
      refine sum_le_sum fun n h => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp h
      have hx : (0:ℝ) < n := Nat.cast_pos.mpr hl
      have hh := Real.rpow_le_rpow hx.le (Nat.cast_le.mpr hu : (n:ℝ) ≤ N) hp.le
      refine le_trans (b := (n:ℝ)^p*f n) ?_
        (mul_le_mul_of_nonneg_right hh (by unfold f; positivity))
      unfold f
      rw [Real.rpow_add hx,Real.rpow_one]
      exact le_of_eq (by field_simp)
    _ ≤ (N:ℝ)^p*(N:ℝ)^p := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hs.sum_le_tsum _ (fun m _ => by unfold f; positivity)).trans hN) (by positivity)
    _ = _ := by rw [← Real.rpow_add h0,show p+p=e by unfold p; ring]

end FareyGate

#print axioms FareyGate.sample_le
#print axioms FareyGate.pile_compare
#print axioms FareyGate.harmonic_eventually
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

def sparse : Prop :=
  ∀ e : ℝ, 0 < e → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ total N ≤ (N:ℝ)^(1+e)

theorem to_pile {x N : ℕ} {e : ℝ} (he : 0 < e)
    (hx : 1 ≤ x) (hl : x*x ≤ N) (hu : N < (x+1)*(x+1))
    (hw : total N ≤ (N:ℝ)^(1+e))
    (ht : (4:ℝ)^(1+e) ≤ (x:ℝ)^e) (hh : harmonic x ≤ (x:ℝ)^e) :
    ShortGate.pile x ≤ (x:ℝ)^((1/2+5*e/2)+1) := by
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hp : (0:ℝ) < x := zero_lt_one.trans_le hx1
  have hn : (N:ℝ) ≤ 4*((x:ℝ)*x) := by
    have hh' : (N:ℝ) < ((x:ℝ)+1)*(x+1) := by exact_mod_cast hu
    nlinarith [sq_nonneg ((x:ℝ)-1)]
  let p := (3+3*e)/2
  have hb : (x:ℝ)*total N ≤ ((x:ℝ)^p)^2 := by
    calc
      _ ≤ (x:ℝ)*(4*((x:ℝ)*x))^(1+e) :=
        mul_le_mul_of_nonneg_left (hw.trans (Real.rpow_le_rpow
          (Nat.cast_nonneg _) hn (by linarith))) hp.le
      _ = (x:ℝ) * ((4:ℝ)^(1+e) * ((x:ℝ)^(1+e) * (x:ℝ)^(1+e))) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),Real.mul_rpow hp.le hp.le]
      _ ≤ (x:ℝ) * ((x:ℝ)^e * ((x:ℝ)^(1+e) * (x:ℝ)^(1+e))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) hp.le
      _ = _ := by
        rw [← Real.rpow_add hp,← Real.rpow_add hp,pow_two,← Real.rpow_add hp,
          mul_comm (x:ℝ),← Real.rpow_add_one hp.ne']
        congr 1
        unfold p
        ring
  calc
    _ ≤ (x:ℝ)^p * harmonic x := pile_compare hl (by positivity) hb
    _ ≤ (x:ℝ)^p * (x:ℝ)^e := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [← Real.rpow_add hp,show p+e=(1/2+5*e/2)+1 by unfold p; ring]

theorem sparse_pile (h : sparse) : SparsePile := by
  intro b hb L
  let e := (b-1/2)*2/5
  have he : 0 < e := by unfold e; linarith
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (((ht.eventually
    (eventually_ge_atTop ((4:ℝ)^(1+e)))).and (harmonic_eventually he)).and
      ((eventually_ge_atTop L).and (eventually_ge_atTop 1)))
  obtain ⟨N,hN,hw⟩ := h e he (M*M)
  have hm : M ≤ Nat.sqrt N := by rw [← not_lt,Nat.sqrt_lt,not_lt]; exact hN
  obtain ⟨⟨hc,hh⟩,hl,hx⟩ := hM _ hm
  have hr : Nat.sqrt N * Nat.sqrt N ≤ N := by simpa only [pow_two] using Nat.sqrt_le' N
  have hu : N < (Nat.sqrt N+1)*(Nat.sqrt N+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  refine ⟨Nat.sqrt N,hl,?_⟩
  have hs := to_pile he hx hr hu hw hc hh
  rwa [show (1/2:ℝ)+5*e/2=b by unfold e; ring] at hs

end FareyGate

#print axioms FareyGate.to_pile
#print axioms FareyGate.sparse_pile
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace FareyGate

theorem sparse_of_budget (h : budget (1/2)) : sparse := by
  intro e he L
  let a := 1/2+e/4
  have ha : 1/2 < a := by unfold a; linarith
  obtain ⟨K,hK,hf⟩ := h a ha
  have ht := (tendsto_rpow_atTop (half_pos he)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,hL,hn⟩ := ((ht.eventually (eventually_ge_atTop ((K*2^a)^2))).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  change (K*2^a)^2 ≤ (N:ℝ)^(e/2) at hN
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < N := zero_lt_one.trans_le h1
  refine ⟨N,hL,(hf N).trans ?_⟩
  calc
    _ ≤ (K*(2*(N:ℝ))^a)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hK.le
    _ = (K*2^a)^2 * ((N:ℝ)^a)^2 := by
      rw [Real.mul_rpow (by norm_num) hp.le,← mul_assoc,mul_pow (K*2^a)]
    _ ≤ (N:ℝ)^(e/2) * ((N:ℝ)^a)^2 :=
      mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ = _ := by
      rw [pow_two,← Real.rpow_add hp,← Real.rpow_add hp]
      congr 1
      unfold a
      ring

theorem sparse_iff_RH : sparse ↔ RiemannHypothesis :=
  ⟨fun h => RH_of_sparsePile (sparse_pile h),
    fun hr => sparse_of_budget (criterion.mpr hr)⟩

theorem W_iff_sparse : W ↔ sparse := W_iff_RH.trans sparse_iff_RH.symm

#check sparse
#check sparse_iff_RH
#check W_iff_sparse

end FareyGate

#print axioms FareyGate.sparse_of_budget
#print axioms FareyGate.sparse_iff_RH
#print axioms FareyGate.W_iff_sparse
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

def feasible (N : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n+1 < N → ((n:ℝ)+1)^2*(z n - z (n+1)) = (μ (n+1):ℝ)

def weight (z : ℕ → ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)*|z n|
def cost (N : ℕ) (z : ℕ → ℝ) : ℝ := ∑ n ∈ range N, weight z n
def center (z : ℕ → ℝ) (n : ℕ) : ℝ := sampleM n + ((n:ℝ)+1)^2*z n

theorem sample_step (n : ℕ) :
    sampleM (n+1) = sampleM n + (μ (n+1):ℝ) := by
  unfold sampleM mertens
  rw [sum_range_succ,Int.cast_add]

theorem weight_nn (z : ℕ → ℝ) (n : ℕ) : 0 ≤ weight z n := by
  unfold weight
  positivity

theorem cost_nn (N : ℕ) (z : ℕ → ℝ) : 0 ≤ cost N z :=
  sum_nonneg fun n _ => weight_nn z n

theorem center_prev {N n : ℕ} {z : ℕ → ℝ} (h : feasible N z)
    (hn : n+1 < N) :
    center z n = sampleM (n+1) + ((n:ℝ)+1)^2*z (n+1) := by
  rw [center,sample_step,← h n hn]
  ring

theorem center_prefix {N : ℕ} {z : ℕ → ℝ} (h : feasible N z)
    {n : ℕ} (hn : n < N) :
    center z n = ∑ j ∈ range (n+1), (2*(j:ℝ)+1)*z j := by
  induction n with
  | zero => simp [center,sample_zero]
  | succ n ih =>
    rw [sum_range_succ,← ih (by omega),center_prev h hn]
    unfold center
    push_cast
    ring

theorem center_cost {N n : ℕ} {z : ℕ → ℝ} (h : feasible N z)
    (hn : n < N) :
    |center z n| ≤ 2*cost N z := by
  rw [center_prefix h hn,cost,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun i _ _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (weight_nn z i)))
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*(j:ℝ)+1),weight,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end StairGate

#print axioms StairGate.sample_step
#print axioms StairGate.weight_nn
#print axioms StairGate.cost_nn
#print axioms StairGate.center_prev
#print axioms StairGate.center_prefix
#print axioms StairGate.center_cost
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

theorem pile_cost {N : ℕ} {z : ℕ → ℝ} (h : feasible N z) (hN : 1 ≤ N) :
    pile N ≤ 3*(N:ℝ)*cost N z := by
  rw [pile_range hN]
  calc
    _ ≤ ∑ j ∈ range N, (2*cost N z + (N:ℝ)*weight z j) := by
      refine sum_le_sum fun j hj => ?_
      have hn := mem_range.mp hj
      have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast (by omega : j+1 ≤ N)
      have he : sampleM j = center z j - ((j:ℝ)+1)^2*z j := by unfold center; ring
      rw [he]
      refine (abs_sub _ _).trans (add_le_add (center_cost h hn) ?_)
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_right hj' (weight_nn z j)
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      unfold cost
      ring

def sparse : Prop :=
  ∀ a : ℝ, 1/2 < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ z : ℕ → ℝ, feasible N z ∧ cost N z ≤ (N:ℝ)^a

theorem sparse_pile (h : sparse) : SparsePile := by
  intro b hb L
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((ht.eventually
    (eventually_ge_atTop 3)).and (eventually_ge_atTop 1)).and (eventually_ge_atTop L))
  obtain ⟨N,hN,z,hz,hc⟩ := h a ha K
  obtain ⟨⟨ht',hn⟩,hl⟩ := hK N hN
  change 3 ≤ (N:ℝ)^(b-a) at ht'
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hl,(pile_cost hz hn).trans ?_⟩
  calc
    _ ≤ (N:ℝ)^(b-a)*N*(N:ℝ)^a :=
      mul_le_mul (mul_le_mul_of_nonneg_right ht' hp.le) hc (cost_nn _ _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add_one hp.ne',← Real.rpow_add hp,show b-a+1+a=b+1 by ring]

end StairGate

#print axioms StairGate.pile_cost
#print axioms StairGate.sparse_pile
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

def head (n : ℕ) : ℝ := ∑ j ∈ range n, (μ (j+1):ℝ)/((j:ℝ)+1)^2
def tail (N n : ℕ) : ℝ := head (N-1) - head n

theorem tail_end {N n : ℕ} (h : n+1=N) : tail N n = 0 := by
  unfold tail
  rw [show N-1=n by omega,sub_self]

theorem tail_feasible (N : ℕ) : feasible N (tail N) := by
  intro n _
  unfold tail head
  rw [sum_range_succ]
  have hp : ((n:ℝ)+1)^2 ≠ 0 := by positivity
  field_simp
  ring

theorem slide {x y A B U : ℝ} (hx : 0 ≤ x) (he : x ≤ y)
    (ha : |A| ≤ U) (hb : |A+y*B| ≤ U) :
    |A+x*B| ≤ U := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  rcases le_total 0 B with hp|hp
  · have ht := mul_le_mul_of_nonneg_right he hp
    have hv := mul_nonneg hx hp
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have ht := mul_le_mul_of_nonpos_right he hp
    have hv := mul_nonpos_of_nonneg_of_nonpos hx hp
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem center_bound {U : ℝ} {N : ℕ} (h : ∀ k : ℕ, k < N → |sampleM k| ≤ U)
    {n : ℕ} (hn : n < N) : |center (tail N) n| ≤ U := by
  have H (d : ℕ) : ∀ k : ℕ, k+1+d=N → |center (tail N) k| ≤ U := by
    induction d with
    | zero =>
      intro k hk
      rw [center,tail_end (show k+1=N by omega),mul_zero,add_zero]
      exact h k (by omega)
    | succ d ih =>
      intro k hk
      have ht : k+1 < N := by omega
      have hb := ih (k+1) (by omega)
      unfold center at hb
      rw [center_prev (tail_feasible N) ht]
      refine slide (by positivity) ?_ (h _ ht) hb
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact H (N-(n+1)) n (by omega)

end StairGate

#print axioms StairGate.tail_end
#print axioms StairGate.tail_feasible
#print axioms StairGate.slide
#print axioms StairGate.center_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

theorem weight_le {U : ℝ} {N : ℕ} (h : ∀ k : ℕ, k < N → |sampleM k| ≤ U)
    {n : ℕ} (hn : n < N) :
    weight (tail N) n ≤ 2*U*(1/((n:ℝ)+1)) := by
  have hh := (abs_sub (center (tail N) n) (sampleM n)).trans
    (add_le_add (center_bound h hn) (h _ hn))
  rw [center,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)]
  unfold weight
  linarith only [hh]

theorem tail_cost {U : ℝ} {N : ℕ} (h : ∀ k : ℕ, k < N → |sampleM k| ≤ U) :
    cost N (tail N) ≤ 2*U*FareyGate.harmonic N := by
  unfold cost FareyGate.harmonic
  rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ range N, 2*U*(1/((n:ℝ)+1)) :=
      sum_le_sum fun n hn => weight_le h (mem_range.mp hn)
    _ = _ := by
      refine sum_bij' (fun n _ => n+1) (fun n _ => n-1) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        exact mem_Icc.mpr ⟨by omega,mem_range.mp hn⟩
      · intro n hn
        obtain ⟨h1,h2⟩ := mem_Icc.mp hn
        exact mem_range.mpr (by omega)
      · intro n _
        omega
      · intro n hn
        have hh := (mem_Icc.mp hn).1
        omega
      · intro n _
        simp

end StairGate

#print axioms StairGate.weight_le
#print axioms StairGate.tail_cost
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

theorem tail_eventually (h : RiemannHypothesis) {a : ℝ} (ha : 1/2 < a) :
    ∀ᶠ N : ℕ in atTop, cost N (tail N) ≤ (N:ℝ)^a := by
  obtain ⟨p,hp,hpa⟩ := exists_between ha
  let e := (a-p)/2
  have he : 0 < e := by unfold e; linarith
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (ShortGate.right_iff_mertens le_rfl (by norm_num)).mp (right_of_RH h)
  filter_upwards [sample_of_prefix le_rfl hh hp,FareyGate.harmonic_eventually he,
    ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with N hs hw h2 hn
  change 2 ≤ (N:ℝ)^e at h2
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn
  calc
    _ ≤ 2*(N:ℝ)^p*FareyGate.harmonic N := tail_cost hs
    _ ≤ 2*(N:ℝ)^p*(N:ℝ)^e := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ (N:ℝ)^e*(N:ℝ)^p*(N:ℝ)^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN,← Real.rpow_add hN,show e+p+e=a by unfold e; ring]

theorem sparse_of_RH (h : RiemannHypothesis) : sparse := by
  intro a ha L
  obtain ⟨N,hN,hc⟩ := ((eventually_ge_atTop L).and (tail_eventually h ha)).exists
  exact ⟨N,hN,tail N,tail_feasible N,hc⟩

theorem sparse_iff_RH : sparse ↔ RiemannHypothesis :=
  ⟨fun h => RH_of_sparsePile (sparse_pile h),sparse_of_RH⟩

theorem W_iff_sparse : W ↔ sparse := W_iff_RH.trans sparse_iff_RH.symm

#check feasible
#check cost
#check sparse
#check sparse_iff_RH
#check W_iff_sparse

end StairGate

#print axioms StairGate.tail_eventually
#print axioms StairGate.sparse_of_RH
#print axioms StairGate.sparse_iff_RH
#print axioms StairGate.W_iff_sparse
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
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

def arc (w : ℕ → ℝ) (k : ℕ) : ℝ := (k:ℝ)^2*w k

def path (N : ℕ) (w : ℕ → ℝ) : Prop :=
  w N = 0 ∧ ∀ k : ℕ, k < N → 0 ≤ w k ∧
    |arc w (k+1) - arc w k| ≤ 2*(k:ℝ)+1

def payoff (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, w n * (μ n:ℝ)

theorem abel {N : ℕ} (hn : 1 ≤ N) {w : ℕ → ℝ} (hw : w N = 0) :
    payoff N w = ∑ n ∈ Icc 1 (N-1), (w n - w (n+1))*sampleM n := by
  have h := sum_Ioc_by_parts w (fun n => (μ n : ℝ)) (show 0 < N from hn)
  have h0 : (μ 0 : ℝ) = 0 := by simp
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,hw,zero_mul,
    sum_range_one,h0,mul_zero,sub_zero,zero_sub] at h
  rw [payoff,h,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← neg_mul,neg_sub]
  simp only [sampleM,mertens,Int.cast_sum]

theorem arc_zero (w : ℕ → ℝ) : arc w 0 = 0 := by simp [arc]

theorem head_step (n : ℕ) :
    head (n+1) = head n + (μ (n+1):ℝ)/((n:ℝ)+1)^2 := by
  unfold head
  rw [sum_range_succ]

theorem payoff_step (w : ℕ → ℝ) (n : ℕ) :
    arc w (n+1)*(head (n+1)-head n) = w (n+1)*(μ (n+1):ℝ) := by
  rw [head_step,add_sub_cancel_left,arc,Nat.cast_add,Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

end StairGate

#print axioms StairGate.abel
#print axioms StairGate.arc_zero
#print axioms StairGate.head_step
#print axioms StairGate.payoff_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

theorem payoff_range (w : ℕ → ℝ) (N : ℕ) :
    payoff N w = ∑ n ∈ range N, w (n+1)*(μ (n+1):ℝ) := by
  symm
  unfold payoff
  refine sum_bij' (fun n _ => n+1) (fun n _ => n-1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_Icc.mpr ⟨by omega,mem_range.mp hn⟩
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_range.mpr (by omega)
  · intro n _
    omega
  · intro n hn
    have hh := (mem_Icc.mp hn).1
    omega
  · intro n _
    rfl

theorem dual {N : ℕ} {w : ℕ → ℝ} (hw : w N = 0) (C : ℝ) :
    payoff N w = ∑ n ∈ range N,
      (arc w (n+1)-arc w n)*(C-head n) := by
  let t (n : ℕ) := arc w n * (C-head n)
  have ht : (∑ n ∈ range N, (t (n+1)-t n)) = 0 := by
    rw [sum_range_sub]
    simp [t,arc,hw]
  rw [payoff_range,← add_zero (∑ n ∈ range N, w (n+1)*(μ (n+1):ℝ)),← ht,
    ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← payoff_step]
  unfold t
  ring

theorem test_bound {N : ℕ} {w : ℕ → ℝ} (h : path N w) :
    |payoff N w| ≤ 2*cost N (tail N) := by
  rw [dual h.1 (head (N-1)),cost,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul,weight,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith only [(h.2 k (mem_range.mp hk)).2]

end StairGate

#print axioms StairGate.payoff_range
#print axioms StairGate.dual
#print axioms StairGate.test_bound
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

def dropAt (n : ℕ) : ℝ := if 0 ≤ sampleM n then 1 else 0
def counted (k : ℕ) : ℝ := ∑ n ∈ range k, dropAt n
def choosePath (N k : ℕ) : ℝ := (counted N - counted k)/(N:ℝ)

theorem drop_bounds (n : ℕ) : 0 ≤ dropAt n ∧ dropAt n ≤ 1 := by
  unfold dropAt
  split <;> norm_num

theorem count_bounds {k N : ℕ} (hk : k ≤ N) :
    0 ≤ counted N - counted k ∧ counted N - counted k ≤ N := by
  have hz : 0 ≤ counted k := sum_nonneg fun n _ => (drop_bounds n).1
  have hh : counted k ≤ counted N :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun n _ _ => (drop_bounds n).1)
  have hu : counted N ≤ N := by
    calc
      _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => (drop_bounds n).2
      _ = _ := by simp
  constructor <;> linarith

theorem path_step (N k : ℕ) :
    choosePath N k - choosePath N (k+1) = dropAt k/(N:ℝ) := by
  unfold choosePath counted
  rw [sum_range_succ]
  ring

theorem chosen (N : ℕ) : path N (choosePath N) := by
  refine ⟨by simp [choosePath],?_⟩
  intro k hk
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn : (k:ℝ)+1 ≤ N := by exact_mod_cast (by omega : k+1 ≤ N)
  have hw : 0 ≤ choosePath N k := div_nonneg (count_bounds hk.le).1 hp.le
  have h1 : choosePath N k ≤ 1 := (div_le_one hp).mpr (count_bounds hk.le).2
  refine ⟨hw,?_⟩
  have he : arc (choosePath N) (k+1) - arc (choosePath N) k =
      (2*(k:ℝ)+1)*choosePath N k - ((k:ℝ)+1)^2*(dropAt k/(N:ℝ)) := by
    rw [← path_step,arc,arc,Nat.cast_add,Nat.cast_one]
    ring
  have h0 := (drop_bounds k).1
  have ha : ((k:ℝ)+1)^2*(dropAt k/(N:ℝ)) ≤ (k:ℝ)+1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    calc
      _ ≤ ((k:ℝ)+1)^2 := mul_le_of_le_one_right (by positivity) (drop_bounds k).2
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hn (by positivity)
  rw [he,abs_le]
  constructor
  · linarith only [ha,Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg (show 0 ≤ 2*(k:ℝ)+1 by positivity) hw]
  · exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right (by positivity) h1)

end StairGate

#print axioms StairGate.drop_bounds
#print axioms StairGate.count_bounds
#print axioms StairGate.path_step
#print axioms StairGate.chosen
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

theorem earned {N : ℕ} (hn : 1 ≤ N) :
    side 1 N = 2*(N:ℝ)*payoff N (choosePath N) := by
  have hp : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [side,abel hn (chosen N).1,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [path_step,dropAt]
  split
  · rename_i hh
    rw [abs_of_nonneg hh]
    field_simp
    ring
  · rename_i hh
    rw [abs_of_neg (lt_of_not_ge hh)]
    ring

def positiveTest : Prop :=
  ∀ a : ℝ, 1/2 < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ w : ℕ → ℝ, path N w → payoff N w ≤ (N:ℝ)^a

def selectedTest : Prop :=
  ∀ a : ℝ, 1/2 < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    payoff N (choosePath N) ≤ (N:ℝ)^a

theorem positive_of_RH (h : RiemannHypothesis) : positiveTest := by
  intro a ha L
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,⟨hc,h2⟩,hl,hn⟩ := (((tail_eventually h hb).and
    (ht.eventually (eventually_ge_atTop 2))).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  change 2 ≤ (N:ℝ)^(a-b) at h2
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hl,fun w hw => (le_abs_self _).trans ((test_bound hw).trans ?_)⟩
  calc
    _ ≤ (N:ℝ)^(a-b)*(N:ℝ)^b :=
      mul_le_mul h2 hc (cost_nn _ _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp,sub_add_cancel]

theorem selected_of_positive (h : positiveTest) : selectedTest := by
  intro a ha L
  obtain ⟨N,hn,hw⟩ := h a ha L
  exact ⟨N,hn,hw _ (chosen N)⟩

end StairGate

#print axioms StairGate.earned
#print axioms StairGate.positive_of_RH
#print axioms StairGate.selected_of_positive
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace StairGate

theorem side_of_selected (h : selectedTest) : SparseSide (1/2) := by
  intro a ha L
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((ht.eventually
    (eventually_ge_atTop 2)).and (eventually_ge_atTop 1)).and (eventually_ge_atTop L))
  obtain ⟨N,hN,hw⟩ := h b hb K
  obtain ⟨⟨h2,hn⟩,hl⟩ := hK N hN
  change 2 ≤ (N:ℝ)^(a-b) at h2
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hl,1,by norm_num,?_⟩
  rw [earned hn]
  calc
    _ ≤ 2*(N:ℝ)*(N:ℝ)^b := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ (N:ℝ)^(a-b)*N*(N:ℝ)^b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hp.le) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add_one hp.ne',← Real.rpow_add hp,show a-b+1+b=a+1 by ring]

theorem positive_iff_RH : positiveTest ↔ RiemannHypothesis :=
  ⟨fun h => RH_iff_side.mpr (side_of_selected (selected_of_positive h)),positive_of_RH⟩

theorem selected_iff_RH : selectedTest ↔ RiemannHypothesis :=
  ⟨fun h => RH_iff_side.mpr (side_of_selected h),
    fun h => selected_of_positive (positive_of_RH h)⟩

theorem W_iff_positive : W ↔ positiveTest := W_iff_RH.trans positive_iff_RH.symm
theorem W_iff_selected : W ↔ selectedTest := W_iff_RH.trans selected_iff_RH.symm

#check path
#check payoff
#check selectedTest
#check positiveTest
#check W_iff_positive
#check W_iff_selected

end StairGate

#print axioms StairGate.side_of_selected
#print axioms StairGate.positive_iff_RH
#print axioms StairGate.selected_iff_RH
#print axioms StairGate.W_iff_positive
#print axioms StairGate.W_iff_selected
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

def seen (f : ℕ → ℤ) (s : ℤ) (k : ℕ) :=
  ((Icc 1 k).filter fun n => f n = s).card

theorem seen_mono (f : ℕ → ℤ) (s : ℤ) : Monotone (seen f s) := by
  intro a b hab
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl hab))

theorem seen_bound (f : ℕ → ℤ) (s : ℤ) (k : ℕ) : seen f s k ≤ k := by
  unfold seen
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [Nat.card_Icc]
  omega

theorem hit (f : ℕ → ℤ) (s : ℤ) (N j : ℕ) :
    ∃ k : ℕ, N ≤ k ∨ j < seen f s k :=
  ⟨N,Or.inl le_rfl⟩

def place (f : ℕ → ℤ) (s : ℤ) (N j : ℕ) := Nat.find (hit f s N j)

theorem place_le (f : ℕ → ℤ) (s : ℤ) (N j : ℕ) : place f s N j ≤ N :=
  Nat.find_min' (hit f s N j) (Or.inl le_rfl)

theorem place_iff (f : ℕ → ℤ) (s : ℤ) (j : ℕ) {N k : ℕ} (hk : k < N) :
    place f s N j ≤ k ↔ j < seen f s k := by
  unfold place
  constructor
  · intro h
    rcases Nat.find_spec (hit f s N j) with hN | hj
    · omega
    exact lt_of_lt_of_le hj (seen_mono f s h)
  · exact fun h => Nat.find_min' (hit f s N j) (Or.inr h)

theorem place_pos (f : ℕ → ℤ) (s : ℤ) (j : ℕ) {N : ℕ} (hn : 1 ≤ N) :
    1 ≤ place f s N j := by
  by_contra! h
  have ht := (place_iff f s j (show 0 < N from hn)).mp (by omega)
  have hz := seen_bound f s 0
  omega

end MatchGate

#print axioms MatchGate.seen_mono
#print axioms MatchGate.seen_bound
#print axioms MatchGate.hit
#print axioms MatchGate.place_le
#print axioms MatchGate.place_iff
#print axioms MatchGate.place_pos
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

def travel (f : ℕ → ℤ) (N : ℕ) (p : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range N, (↑(place f (-1) N (p j) - place f 1 N j) : ℝ)

def across (N a b : ℕ) (p : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range N, if b ≤ p j ∧ j < a then (1:ℝ) else 0

theorem interval_sum {a b N : ℕ} (ha : 1 ≤ a) (hb : b ≤ N) :
    (∑ k ∈ Icc 1 (N-1), if a ≤ k ∧ k < b then (1:ℝ) else 0) =
      (↑(b-a):ℝ) := by
  have he : (Icc 1 (N-1)).filter (fun k => a ≤ k ∧ k < b) = Ico a b := by
    ext k
    rw [mem_filter,mem_Icc,mem_Ico]
    omega
  rw [sum_boole,he,Nat.card_Ico]

theorem travel_cut (f : ℕ → ℤ) {N : ℕ} (hn : 1 ≤ N) (p : ℕ → ℕ) :
    travel f N p =
      ∑ k ∈ Icc 1 (N-1), across N (seen f 1 k) (seen f (-1) k) p := by
  unfold travel across
  rw [sum_comm (s := Icc 1 (N-1))]
  refine sum_congr rfl fun j _ => ?_
  rw [← interval_sum (place_pos f 1 j hn) (place_le f (-1) N (p j))]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < N := by have := (mem_Icc.mp hk).2; omega
  have he : k < place f (-1) N (p j) ↔ seen f (-1) k ≤ p j := by
    rw [← not_le,place_iff f (-1) (p j) hk',not_lt]
  simp only [place_iff f 1 j hk', he, and_comm]

theorem across_id {N a : ℕ} (ha : a ≤ N) (b : ℕ) :
    across N a b id = (↑(a-b):ℝ) := by
  have he : (range N).filter (fun j => b ≤ id j ∧ j < a) = Ico b a := by
    ext j
    rw [mem_filter,mem_range,mem_Ico,id_eq]
    omega
  rw [across,sum_boole,he,Nat.card_Ico]

end MatchGate

#print axioms MatchGate.interval_sum
#print axioms MatchGate.travel_cut
#print axioms MatchGate.across_id
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

def reorder (N : ℕ) (p : ℕ → ℕ) : Prop :=
  Set.BijOn p (↑(range N)) (↑(range N))

theorem reorder_id (N : ℕ) : reorder N id :=
  Set.bijOn_id _

theorem reorder_sum {N : ℕ} {p : ℕ → ℕ} (h : reorder N p) (g : ℕ → ℝ) :
    (∑ i ∈ range N, g (p i)) = ∑ i ∈ range N, g i := by
  refine sum_bij (fun i _ => p i) (fun i hi => h.1 hi) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    exact h.2.1 hi hj he
  · intro j hj
    obtain ⟨i,hi,he⟩ := h.2.2 hj
    exact ⟨i,hi,he⟩

theorem below_sum {N a : ℕ} (ha : a ≤ N) :
    (∑ i ∈ range N, if i < a then (1:ℝ) else 0) = a := by
  have he : (range N).filter (fun i => i < a) = range a := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [sum_boole,he,card_range]

theorem across_min {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    {p : ℕ → ℕ} (hp : reorder N p) : across N a b id ≤ across N a b p := by
  have ht : (a:ℝ) - b ≤ across N a b p := by
    rw [← below_sum ha,← below_sum hb,
      ← reorder_sum hp (fun i => if i < b then (1:ℝ) else 0),← sum_sub_distrib,across]
    refine sum_le_sum fun i _ => ?_
    by_cases hj : p i < b
    · by_cases hi : i < a <;> simp [hi,hj,not_le.mpr hj]
    · by_cases hi : i < a <;> simp [hi,hj,le_of_not_gt hj]
  rw [across_id ha]
  rcases le_total b a with h|h
  · rwa [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    unfold across
    exact sum_nonneg fun i _ => by split <;> norm_num

theorem travel_min (f : ℕ → ℤ) {N : ℕ} (hn : 1 ≤ N) {p : ℕ → ℕ}
    (hp : reorder N p) : travel f N id ≤ travel f N p := by
  rw [travel_cut f hn, travel_cut f hn]
  refine sum_le_sum fun k hk => ?_
  have ht : k ≤ N := le_trans (mem_Icc.mp hk).2 (Nat.sub_le N 1)
  exact across_min ((seen_bound _ _ _).trans ht) ((seen_bound _ _ _).trans ht) hp

end MatchGate

#print axioms MatchGate.reorder_id
#print axioms MatchGate.reorder_sum
#print axioms MatchGate.below_sum
#print axioms MatchGate.across_min
#print axioms MatchGate.travel_min
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

theorem counts_mu (k : ℕ) :
    (seen (fun n => μ n) 1 k:ℝ) - seen (fun n => μ n) (-1) k = sampleM k := by
  have he : Icc 1 k = Ico 1 (k+1) := by ext i; rw [mem_Icc,mem_Ico]; omega
  have hm : sampleM k = ∑ n ∈ Icc 1 k, (μ n:ℝ) := by
    rw [sampleM,mertens,Int.cast_sum,he,sum_Ico_eq_sub _ (by omega : 1 ≤ k+1),sum_range_one]
    simp
  rw [hm,seen,seen,natCast_card_filter,natCast_card_filter,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases moebius_eq_or n with h|h|h <;> norm_num [h]

theorem twice {a b : ℕ} :
    |(a:ℝ)-b| + ((a:ℝ)-b) = 2*(↑(a-b):ℝ) := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),Nat.cast_sub h]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),Nat.sub_eq_zero_of_le h]
    simp

theorem cost_mu {N : ℕ} (hn : 1 ≤ N) :
    travel (fun n => μ n) N id = (N:ℝ)*StairGate.payoff N (StairGate.choosePath N) := by
  have he : side 1 N = 2*travel (fun n => μ n) N id := by
    rw [travel_cut _ hn,side,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have ht : k ≤ N := le_trans (mem_Icc.mp hk).2 (Nat.sub_le N 1)
    rw [one_mul,← counts_mu,across_id ((seen_bound _ _ _).trans ht)]
    exact twice
  linarith only [he,StairGate.earned hn]

end MatchGate

#print axioms MatchGate.counts_mu
#print axioms MatchGate.twice
#print axioms MatchGate.cost_mu
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

def cheap (f : ℕ → ℤ) : Prop :=
  ∀ a : ℝ, 1/2 < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ p : ℕ → ℕ, reorder N p ∧ travel f N p ≤ (N:ℝ)^(a+1)

theorem cheap_iff_selected : cheap (fun n => μ n) ↔ StairGate.selectedTest := by
  constructor
  · intro h a ha L
    obtain ⟨N,hN,p,hp,ht⟩ := h a ha (max 1 L)
    have hn : 1 ≤ N := (le_max_left _ _).trans hN
    have hpos : (0:ℝ) < N := Nat.cast_pos.mpr hn
    refine ⟨N,(le_max_right _ _).trans hN,?_⟩
    have hh := (travel_min _ hn hp).trans ht
    rw [cost_mu hn,Real.rpow_add_one hpos.ne',mul_comm _ (N:ℝ)] at hh
    exact le_of_mul_le_mul_left hh hpos
  · intro h a ha L
    obtain ⟨N,hN,ht⟩ := h a ha (max 1 L)
    have hn : 1 ≤ N := (le_max_left _ _).trans hN
    have hpos : (0:ℝ) < N := Nat.cast_pos.mpr hn
    refine ⟨N,(le_max_right _ _).trans hN,id,reorder_id N,?_⟩
    rw [cost_mu hn,Real.rpow_add_one hpos.ne',mul_comm _ (N:ℝ)]
    exact mul_le_mul_of_nonneg_left ht hpos.le

theorem cheap_iff_RH : cheap (fun n => μ n) ↔ RiemannHypothesis :=
  cheap_iff_selected.trans StairGate.selected_iff_RH

theorem W_iff_cheap : W ↔ cheap (fun n => μ n) :=
  W_iff_RH.trans cheap_iff_RH.symm

#check place
#check travel
#check travel_min
#check cheap
#check cheap_iff_RH
#check W_iff_cheap

end MatchGate

#print axioms MatchGate.cheap_iff_selected
#print axioms MatchGate.cheap_iff_RH
#print axioms MatchGate.W_iff_cheap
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
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

theorem counts_L (k : ℕ) :
    (seen (fun n => liouville n) 1 k:ℝ) - seen (fun n => liouville n) (-1) k =
      partialL k := by
  rw [partialL,seen,seen,natCast_card_filter,natCast_card_filter,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  have ha : |liouville n| ≤ (1:ℤ) := by exact_mod_cast liouville_abs n
  have hb := abs_le.mp ha
  have hc : liouville n = 0 ∨ liouville n = 1 ∨ liouville n = -1 := by omega
  rcases hc with h|h|h <;> norm_num [h]

theorem cost_L {N : ℕ} (hn : 1 ≤ N) :
    RawGate.budget 1 N = 2*travel (fun n => liouville n) N id := by
  rw [travel_cut _ hn,RawGate.budget,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have ht : k ≤ N := le_trans (mem_Icc.mp hk).2 (Nat.sub_le N 1)
  rw [one_mul,← counts_L,across_id ((seen_bound _ _ _).trans ht)]
  exact twice

theorem sparse_of_cheap_L (h : cheap (fun n => liouville n)) :
    RawGate.SparseL (1/2) := by
  intro a ha L
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((ht.eventually
    (eventually_ge_atTop 2)).and (eventually_ge_atTop 1)).and (eventually_ge_atTop L))
  obtain ⟨N,hN,p,hp,hw⟩ := h b hb K
  obtain ⟨⟨h2,hn⟩,hl⟩ := hK N hN
  change 2 ≤ (N:ℝ)^(a-b) at h2
  have hpos : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hl,1,by norm_num,?_⟩
  rw [cost_L hn]
  calc
    _ ≤ 2*(N:ℝ)^(b+1) := mul_le_mul_of_nonneg_left
      ((travel_min _ hn hp).trans hw) (by norm_num)
    _ ≤ (N:ℝ)^(a-b)*(N:ℝ)^(b+1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← Real.rpow_add hpos,show a-b+(b+1)=a+1 by ring]

end MatchGate

#print axioms MatchGate.counts_L
#print axioms MatchGate.cost_L
#print axioms MatchGate.sparse_of_cheap_L
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MatchGate

theorem cheap_L_of_W (hw : W) : cheap (fun n => liouville n) := by
  have h := RawGate.W_iff_liouville.mp hw
  intro a ha L
  obtain ⟨p,hp,hu⟩ := exists_between ha
  obtain ⟨K,hK,hf⟩ := h p hp
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hu)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,hL,hn⟩ := ((ht.eventually (eventually_ge_atTop K)).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  change K ≤ (N:ℝ)^(a-p) at hN
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hL,id,reorder_id N,?_⟩
  rw [travel_cut _ hn]
  calc
    _ ≤ ∑ _k ∈ Icc 1 (N-1), (N:ℝ)^a := by
      refine sum_le_sum fun k hk => ?_
      have hh := (mem_Icc.mp hk).2
      have hr : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N by omega)
      have he : across N (seen (fun n => liouville n) 1 k)
          (seen (fun n => liouville n) (-1) k) id ≤ |partialL k| := by
        have hw : k ≤ N := le_trans hh (Nat.sub_le N 1)
        rw [across_id ((seen_bound _ _ _).trans hw)]
        have hv : |partialL k| + partialL k = 2*(↑(seen (fun n => liouville n) 1 k -
            seen (fun n => liouville n) (-1) k):ℝ) := by rw [← counts_L]; exact twice
        linarith only [hv,le_abs_self (partialL k)]
      refine he.trans ?_
      rw [RawGate.partialL_range]
      refine (hf k).trans ?_
      calc
        _ ≤ (N:ℝ)^(a-p) * (N:ℝ)^p :=
          mul_le_mul hN (Real.rpow_le_rpow (by positivity) hr (by linarith))
            (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Real.rpow_add_one hx.ne',mul_comm _ (N:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega)) (by positivity)


theorem W_iff_cheap_L : W ↔ cheap (fun n => liouville n) :=
  ⟨cheap_L_of_W,fun h => RawGate.W_iff_sparseL.mpr (sparse_of_cheap_L h)⟩

theorem cheap_L_iff_RH : cheap (fun n => liouville n) ↔ RiemannHypothesis :=
  W_iff_cheap_L.symm.trans W_iff_RH

#check W_iff_cheap_L
#check cheap_L_iff_RH

end MatchGate

#print axioms MatchGate.cheap_L_of_W
#print axioms MatchGate.W_iff_cheap_L
#print axioms MatchGate.cheap_L_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

def jump (n k : ℕ) : ℂ :=
  if k = 0 then 0 else 1 - (if n ∣ k then (n:ℂ) else 0)

def col (n k : ℕ) : ℂ := ↑(k % n)

theorem counted {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ j ∈ Icc 1 k, if n ∣ j then (n:ℂ) else 0) =
      (↑(k/n):ℂ)*n := by
  have he := multiples (Nat.cast_nonneg (α := ℝ) k) hn (fun _ => (n:ℂ))
  rw [Nat.floor_natCast,Nat.floor_div_eq_div,
    sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at he
  exact he.symm

theorem jump_prefix {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ j ∈ range (k+1), jump n j) = col n k := by
  have he : Icc 1 k = Ico 1 (k+1) := by ext i; rw [mem_Icc,mem_Ico]; omega
  have hz : jump n 0 = 0 := by simp [jump]
  have h : (∑ j ∈ Icc 1 k, jump n j) = (∑ j ∈ range (k+1), jump n j) := by
    rw [he,sum_Ico_eq_sub _ (by omega : 1 ≤ k+1),sum_range_one,hz,sub_zero]
  rw [← h]
  have hj : (∑ j ∈ Icc 1 k, jump n j) =
      ∑ j ∈ Icc 1 k, (1 - (if n ∣ j then (n:ℂ) else 0)) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_Icc.mp hj).1
    rw [jump,if_neg (by omega)]
  rw [hj,sum_sub_distrib,counted hn,sum_const,nsmul_eq_mul,mul_one,
    Nat.card_Icc,Nat.add_sub_cancel,sub_eq_iff_eq_add,col,mul_comm]
  exact_mod_cast (Nat.mod_add_div k n).symm

end ResidGate

#print axioms ResidGate.counted
#print axioms ResidGate.jump_prefix
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

def score (M : ℕ) (w u : ℕ → ℂ) :=
  w M*u M - ∑ k ∈ Icc 1 (M-1), (w (k+1)-w k)*u k

theorem score_const {M : ℕ} (hm : 1 ≤ M) (w : ℕ → ℂ) :
    score M w (fun _ => 1) = w 1 := by
  have he : Icc 1 (M-1) = Ico 1 M := by ext i; rw [mem_Icc,mem_Ico]; omega
  simp only [score,mul_one,he,sum_Ico_sub _ hm]
  ring

theorem score_col {M n : ℕ} (hm : 1 ≤ M) (hn : 1 ≤ n) (w : ℕ → ℂ) :
    score M w (col n) = ∑ k ∈ Icc 1 M, w k * jump n k := by
  have h := sum_Ioc_by_parts w (jump n) (show 0 < M from hm)
  simp only [← Icc_add_one_left_eq_Ioc,zero_add,smul_eq_mul,
    jump_prefix hn,mul_zero,sub_zero,col,Nat.zero_mod,
    Nat.cast_zero] at h
  exact h.symm

def probe (s : ℂ) (M k : ℕ) := wave s ((M:ℝ)/k)

theorem score_probe (s : ℂ) {M n : ℕ} (hm : 1 ≤ M) (hn : 1 ≤ n) :
    score M (probe s M) (col n) = comb s M - n * comb s ((M:ℝ)/n) := by
  have he := multiples (Nat.cast_nonneg (α := ℝ) M) hn (probe s M)
  simp only [probe,Nat.cast_mul,div_mul_eq_div_div,Nat.floor_natCast] at he
  rw [score_col hm hn, comb, comb,Nat.floor_natCast,he,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := (mem_Icc.mp hk).1
  rw [jump,if_neg (by omega),probe]
  split <;> ring

end ResidGate

#print axioms ResidGate.score_const
#print axioms ResidGate.score_col
#print axioms ResidGate.score_probe
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

def remTerm (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ n ∈ Icc 1 N, c n * (↑(k % n) : ℝ)

def size (N : ℕ) (c : ℕ → ℝ) : ℝ :=
  1 + ∑ n ∈ Icc 1 N, |c n| * n

def energy (M N : ℕ) (c : ℕ → ℝ) :=
  ∑ k ∈ Icc 1 (M-1), (remTerm N c k / k)^2

theorem one_size (N : ℕ) (c : ℕ → ℝ) : 1 ≤ size N c :=
  le_add_of_nonneg_right (sum_nonneg fun n _ => by positivity)

theorem rem_le (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : |remTerm N c k| ≤ size N c := by
  unfold remTerm size
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_))
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mod_lt k (show 0 < n from (mem_Icc.mp hn).1)).le) (abs_nonneg _)

theorem score_rem {M : ℕ} (hm : 1 ≤ M) (w : ℕ → ℂ) (N : ℕ) (c : ℕ → ℝ) :
    score M w (fun k => remTerm N c k) =
      w 1 - ∑ n ∈ Icc 1 N, (c n:ℂ)*score M w (col n) := by
  have h1 := score_const hm w
  simp only [score,remTerm,ofReal_sub,ofReal_one,ofReal_sum,ofReal_mul,
    ofReal_natCast,mul_sub,mul_one,mul_sum,sum_sub_distrib,col] at h1 ⊢
  have he : (∑ n ∈ Icc 1 N, w M*((c n:ℂ)*↑(M % n))) =
      ∑ n ∈ Icc 1 N, (c n:ℂ)*(w M*↑(M % n)) :=
    sum_congr rfl fun _ _ => by ring
  have hx : (∑ k ∈ Icc 1 (M-1), ∑ n ∈ Icc 1 N, (w (k+1)-w k)*
      ((c n:ℂ)*↑(k % n))) =
      ∑ k ∈ Icc 1 (M-1), ∑ n ∈ Icc 1 N, (c n:ℂ)*((w (k+1)-w k)*↑(k % n)) := by
    refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring
  rw [he,hx,sum_comm (s := Icc 1 N) (t := Icc 1 (M-1)),← h1]
  ring

end ResidGate

#print axioms ResidGate.one_size
#print axioms ResidGate.rem_le
#print axioms ResidGate.score_rem
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

theorem step {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re ≤ 1)
    {M k : ℕ} (hm : 1 ≤ M) (hk : 1 ≤ k) (r : ℝ) :
    ‖(probe s M (k+1) - probe s M k)*(r:ℂ)‖ ≤
      ((M:ℝ)^s.re * ‖s‖) * (|r/k| * (1/(k:ℝ)^s.re)) := by
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M from hm)
  have hK : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  let a : ℝ := (M:ℝ) / (k+1:ℕ)
  let b : ℝ := (↑(k+1:ℕ):ℝ) / k
  have ha : 0 < a := by unfold a; positivity
  have hb : 1 ≤ b := by unfold b; rw [one_le_div hK]; push_cast; linarith
  have hb' : b-1 = 1/(k:ℝ) := by unfold b; push_cast; field_simp; ring
  have hab : a*b = (M:ℝ)/k := by unfold a b; field_simp
  have he : probe s M k - probe s M (k+1) = (a:ℂ)^s * ((b:ℂ)^s-1) := by
    rw [probe,probe,wave,wave,add_sub_add_right_eq_sub,← hab,ofReal_mul,
      mul_cpow_ofReal_nonneg ha.le (zero_le_one.trans hb),mul_sub,mul_one]
  have ht : a^s.re ≤ ((M:ℝ)/k)^s.re :=
    Real.rpow_le_rpow ha.le (by rw [← hab]; exact le_mul_of_one_le_right ha.le hb)
      (by linarith)
  rw [norm_mul,norm_sub_rev,he,norm_mul,norm_cpow_eq_rpow_re_of_pos ha,
    Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul ht (power_step hs hu hb)
    (norm_nonneg _) (by positivity)) (abs_nonneg r)).trans_eq ?_
  rw [hb',abs_div,Nat.abs_cast,Real.div_rpow hM.le hK.le]
  ring

theorem ends (s : ℂ) {M : ℕ} (hm : 1 ≤ M) :
    probe s M 1 = (M:ℂ)^s + 1/(s-1) ∧ probe s M M = 1 + 1/(s-1) := by
  have h : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  simp [probe,wave,div_self h]

end ResidGate

#print axioms ResidGate.step
#print axioms ResidGate.ends
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

def height (s : ℂ) : ℝ := Real.sqrt (∑' k : ℕ, 1/(k:ℝ)^(s.re+s.re))

theorem height_nonneg (s : ℂ) : 0 ≤ height s := Real.sqrt_nonneg _

theorem cs {s : ℂ} (hs : 1/2 < s.re) (M N : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ Icc 1 (M-1), |remTerm N c k / k| * (1/(k:ℝ)^s.re)) ≤
      Real.sqrt (energy M N c) * height s := by
  let g (k : ℕ) := 1/(k:ℝ)^(s.re+s.re)
  have hp : ∀ k, 0 ≤ g k := fun k => by unfold g; positivity
  have ht : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hv : (∑ k ∈ Icc 1 (M-1), (1/(k:ℝ)^s.re)^2) ≤ ∑' k, g k := by
    refine le_trans (sum_le_sum fun k hk => ?_) (ht.sum_le_tsum _ (fun k _ => hp k))
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
    unfold g
    rw [div_pow,one_pow,pow_two,Real.rpow_add hk']
  have hr : 0 ≤ energy M N c := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (height_nonneg s))
  rw [mul_pow,Real.sq_sqrt hr,height,Real.sq_sqrt (tsum_nonneg hp)]
  have h := sum_mul_sq_le_sq_mul_sq (Icc 1 (M-1)) (fun k => |remTerm N c k / k|)
    (fun k => 1/(k:ℝ)^s.re)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv hr)

theorem middle {s : ℂ} (hs : 1/2 < s.re) (hu : s.re ≤ 1)
    {M : ℕ} (hm : 1 ≤ M) (N : ℕ) (c : ℕ → ℝ) :
    ‖∑ k ∈ Icc 1 (M-1), (probe s M (k+1) - probe s M k)*(remTerm N c k:ℂ)‖ ≤
      ((M:ℝ)^s.re * ‖s‖) * (Real.sqrt (energy M N c) * height s) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cs hs M N c) (by positivity :
    0 ≤ (M:ℝ)^s.re * ‖s‖))
  rw [mul_sum]
  exact sum_le_sum fun _ hk => step hs.le hu hm (mem_Icc.mp hk).1 _

end ResidGate

#print axioms ResidGate.height_nonneg
#print axioms ResidGate.cs
#print axioms ResidGate.middle
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

theorem column_bound {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) {M n : ℕ} (hm : 1 ≤ M) (hn : 1 ≤ n) :
    ‖score M (probe s M) (col n)‖ ≤ 2*cap s*n := by
  rw [score_probe s hm hn]
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_natCast]
  refine (add_le_add (comb_le hs hu hz _) (mul_le_mul_of_nonneg_left
    (comb_le hs hu hz _) (Nat.cast_nonneg _))).trans ?_
  nlinarith [cap_pos hs]

theorem columns {s : ℂ} (hs : 1/2 ≤ s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) {M : ℕ} (hm : 1 ≤ M) (N : ℕ) (c : ℕ → ℝ) :
    ‖∑ n ∈ Icc 1 N, (c n:ℂ) * score M (probe s M) (col n)‖ ≤
      2*cap s*size N c := by
  refine (norm_sum_le _ _).trans ?_
  have h : 0 < cap s := cap_pos hs
  unfold size
  rw [mul_add,mul_one,mul_sum]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun n hn => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left
    (column_bound hs hu hz hm (mem_Icc.mp hn).1) (abs_nonneg _)).trans_eq (by ring)

def charge (s : ℂ) : ℝ := 1 + 2*‖(1:ℂ)/(s-1)‖ + 2*cap s

theorem charge_pos {s : ℂ} (hs : 1/2 ≤ s.re) : 0 < charge s := by
  have h := cap_pos hs
  unfold charge
  positivity

end ResidGate

#print axioms ResidGate.column_bound
#print axioms ResidGate.columns
#print axioms ResidGate.charge_pos
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

theorem obstruction {s : ℂ} (hs : 1/2 < s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) {M : ℕ} (hm : 1 ≤ M) (N : ℕ) (c : ℕ → ℝ) :
    (M:ℝ)^s.re ≤ charge s * size N c +
        ((M:ℝ)^s.re * ‖s‖) * (Real.sqrt (energy M N c) * height s) := by
  let u := (1:ℂ)/(s-1)
  let S := ∑ n ∈ Icc 1 N, (c n:ℂ) * score M (probe s M) (col n)
  let T := ∑ k ∈ Icc 1 (M-1), (probe s M (k+1) - probe s M k)*(remTerm N c k:ℂ)
  have he : (M:ℂ)^s = ((1+u)*(remTerm N c M:ℂ) - T) + S - u := by
    have h := score_rem hm (probe s M) N c
    rw [score,(ends s hm).1,(ends s hm).2] at h
    change (1+u)*(remTerm N c M:ℂ) - T = (M:ℂ)^s + u - S at h
    rw [h]
    ring
  have hr : ‖(1+u)*(remTerm N c M:ℂ)‖ ≤ (1+‖u‖)*size N c := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (by simpa using norm_add_le (1:ℂ) u) (rem_le N c M)
      (abs_nonneg _) (by positivity)
  have hb := one_size N c
  have hS : ‖S‖ ≤ 2*cap s*size N c := columns hs.le hu hz hm N c
  have hT : ‖T‖ ≤ ((M:ℝ)^s.re * ‖s‖) * (Real.sqrt (energy M N c) * height s) :=
    middle hs hu.le hm N c
  conv_lhs => rw [← norm_natCast_cpow_of_pos (show 0 < M from hm) s,he]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
  unfold charge
  change _ ≤ (1 + 2*‖u‖ + 2*cap s)*size N c + _
  nlinarith [norm_nonneg u]

end ResidGate

#print axioms ResidGate.obstruction
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Complex Finset ShortGate

namespace ResidGate

def Fits (L M N : ℕ) (c : ℕ → ℝ) : Prop :=
  1 ≤ M ∧ (L:ℝ)^2 * (size N c)^2 ≤ M ∧ (L:ℝ)^2 * energy M N c ≤ 1

def Certificates : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ (M N : ℕ) (c : ℕ → ℚ), Fits L M N (fun k => (c k:ℝ))

theorem fits_bound {s : ℂ} (hs : 1/2 < s.re) (hz : riemannZeta s = 0)
    {L M N : ℕ} {c : ℕ → ℝ} (h : Fits L M N c) :
    (L:ℝ) ≤ charge s + ‖s‖*height s := by
  obtain ⟨hm,hb,he⟩ := h
  have hu : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hp : 0 < (M:ℝ)^s.re := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _
  have ht : 0 ≤ energy M N c := sum_nonneg fun _ _ => sq_nonneg _
  have hb' : (L:ℝ)*size N c ≤ (M:ℝ)^s.re := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hs.le)
    rw [← Real.sqrt_eq_rpow]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hb
  have he' : (L:ℝ)*Real.sqrt (energy M N c) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt ht,one_pow]
    exact he
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (L:ℝ) * (charge s * size N c +
        ((M:ℝ)^s.re * ‖s‖) * (Real.sqrt (energy M N c) * height s)) :=
        mul_le_mul_of_nonneg_left (obstruction hs hu hz hm N c) (Nat.cast_nonneg _)
    _ = charge s*((L:ℝ)*size N c) +
          ((M:ℝ)^s.re * ‖s‖ * height s)*((L:ℝ)*Real.sqrt (energy M N c)) := by ring
    _ ≤ charge s * (M:ℝ)^s.re + ((M:ℝ)^s.re * ‖s‖ * height s)*1 :=
      add_le_add (mul_le_mul_of_nonneg_left hb' (charge_pos hs.le).le)
        (mul_le_mul_of_nonneg_left he' (mul_nonneg
          (mul_nonneg hp.le (norm_nonneg _)) (height_nonneg s)))
    _ = _ := by ring

theorem RH_of_certificates (h : Certificates) : RiemannHypothesis := by
  apply RH_of_right
  intro s hs hz
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (charge s + ‖s‖*height s))
  have h1 : 1 ≤ L := by exact_mod_cast (le_max_left _ _).trans hL.le
  obtain ⟨M,N,c,hc⟩ := h L h1
  exact (not_lt_of_ge (fits_bound hs hz hc)) (lt_of_le_of_lt (le_max_right _ _) hL)

theorem W_of_certificates (h : Certificates) : W :=
  W_of_RH (RH_of_certificates h)

end ResidGate

#print axioms ResidGate.fits_bound
#print axioms ResidGate.RH_of_certificates
#print axioms ResidGate.W_of_certificates
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

def tally (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n+1), f k

def line (f : ℕ → ℤ) (t : ℝ) (n : ℕ) := t * (tally f n:ℝ)

def ridge (u : ℕ → ℝ) (q : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → u k - q*k < u n - q*n

open Classical in
def heights (u : ℕ → ℝ) (q : ℝ) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun n => 0 < n ∧ ridge u q n)

theorem mem_heights {u : ℕ → ℝ} {q : ℝ} {N n : ℕ} :
    n ∈ heights u q N ↔ n < N ∧ 0 < n ∧ ridge u q n := by
  simp [heights]

theorem heights_mono (u : ℕ → ℝ) (q : ℝ) {n N : ℕ} (hn : n ≤ N) :
    (heights u q n).card ≤ (heights u q N).card := by
  apply card_le_card
  intro k hk
  rw [mem_heights] at hk ⊢
  exact ⟨hk.1.trans_le hn,hk.2⟩

theorem heights_succ {u : ℕ → ℝ} {q : ℝ} {n : ℕ} (h : 0 < n) (hr : ridge u q n) :
    (heights u q (n+1)).card = (heights u q n).card + 1 := by
  have he : heights u q (n+1) = insert n (heights u q n) := by
    ext k
    rw [mem_heights,mem_insert,mem_heights]
    by_cases hk : k = n
    · subst k
      exact iff_of_true ⟨by omega,h,hr⟩ (Or.inl rfl)
    · simp only [hk,false_or,Nat.lt_succ_iff]
      rw [show k ≤ n ↔ k < n by omega]
  rw [he,card_insert_of_notMem (by simp [mem_heights])]

theorem line_step {f : ℕ → ℤ} (hf : ∀ k, |(f k:ℝ)| ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) : line f t (k+1) ≤ line f t k + 1 := by
  simp only [line,tally,sum_range_succ,Int.cast_add,mul_add]
  have h := (le_abs_self (t*(f (k+1):ℝ))).trans
    ((abs_mul _ _).trans_le (mul_le_one₀ ht (abs_nonneg _) (hf (k+1))))
  linarith

end TrackGate

#print axioms TrackGate.mem_heights
#print axioms TrackGate.heights_mono
#print axioms TrackGate.heights_succ
#print axioms TrackGate.line_step
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem path_bound {u : ℕ → ℝ} (h0 : u 0 = 0) (hu : ∀ k, u (k+1) ≤ u k+1)
    {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    u n - q*n ≤ ((heights u q (n+1)).card:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 0 < n
    · by_cases hr : ridge u q n
      · rw [heights_succ hn hr,Nat.cast_add,Nat.cast_one]
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        have hk := ih k (by omega)
        rw [Nat.cast_succ]
        linarith only [hk,hu k,hq]
      · unfold ridge at hr
        push Not at hr
        obtain ⟨k,hk,h⟩ := hr
        exact h.trans ((ih k hk).trans (Nat.cast_le.mpr
          (heights_mono u q (show k+1 ≤ n+1 by omega))))
    · rw [show n = 0 by omega,h0,Nat.cast_zero,mul_zero,sub_zero]
      positivity

theorem ridge_increases {u : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) {n : ℕ}
    (hr : ridge u q n) {k : ℕ} (hk : k < n) : u k < u n := by
  linarith only [hr k hk,mul_le_mul_of_nonneg_left
    (show (k:ℝ) ≤ n from Nat.cast_le.mpr hk.le) hq]

theorem records_le {f : ℕ → ℤ} (h0 : f 0 = 0) {q R : ℝ} (hq : 0 ≤ q)
    {N : ℕ} (h : ∀ k < N, (tally f k:ℝ) ≤ R) :
    (heights (line f 1) q N).card ≤ ⌊R⌋₊ := by
  have he {i j : ℕ} (hj : j ∈ heights (line f 1) q N) (hi : i < j) :
      tally f i < tally f j := by
    have hh := ridge_increases hq (mem_heights.mp hj).2.2 hi
    simp only [line,one_mul] at hh
    exact_mod_cast hh
  have hp {i : ℕ} (hi : i ∈ heights (line f 1) q N) : 0 < tally f i := by
    simpa [tally,h0] using he hi (mem_heights.mp hi).2.1
  have hh : (heights (line f 1) q N).card ≤ (Icc 1 ⌊R⌋₊).card := by
    apply card_le_card_of_injOn (fun i => (tally f i).toNat)
    · intro i hi
      have hi' : i ∈ heights (line f 1) q N := hi
      have hpos := hp hi'
      refine mem_Icc.mpr ⟨show 1 ≤ (tally f i).toNat by omega,Nat.le_floor ?_⟩
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hpos.le]
      exact h i (mem_heights.mp hi').1
    · intro i hi j hj hEq
      change (tally f i).toNat = (tally f j).toNat at hEq
      have hi' := hp hi
      have hj' := hp hj
      rcases lt_trichotomy i j with hlt|hl|hgt
      · have := he hj hlt
        omega
      · exact hl
      · have := he hi hgt
        omega
  simpa [Nat.card_Icc] using hh

end TrackGate

#print axioms TrackGate.path_bound
#print axioms TrackGate.ridge_increases
#print axioms TrackGate.records_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

def rate (N : ℕ) (a : ℝ) := (N:ℝ)^a/N

def few (f : ℕ → ℤ) : Prop :=
  ∀ a : ℝ, 1/2 < a → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ t : ℝ, |t| = 1 ∧
      ((heights (line f t) (rate N a) N).card:ℝ) ≤ (N:ℝ)^a

def area (f : ℕ → ℤ) (t : ℝ) (N : ℕ) :=
  ∑ k ∈ Icc 1 (N-1), (|(tally f k:ℝ)| + t*(tally f k:ℝ))

theorem rate_nonneg (N : ℕ) (a : ℝ) : 0 ≤ rate N a := by
  unfold rate
  positivity

theorem area_le {f : ℕ → ℤ} (h0 : f 0 = 0) (hf : ∀ k, |(f k:ℝ)| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {t a : ℝ} (ht : |t| = 1)
    (hc : ((heights (line f t) (rate N a) N).card:ℝ) ≤ (N:ℝ)^a) :
    area f t N ≤ 4*(N:ℝ)*(N:ℝ)^a := by
  have hz : line f t 0 = 0 := by simp [line,tally,h0]
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  unfold area
  calc
    _ ≤ ∑ _k ∈ Icc 1 (N-1), 4*(N:ℝ)^a := by
      refine sum_le_sum fun k hk => ?_
      have hk' : k+1 ≤ N := by have := (mem_Icc.mp hk).2; omega
      have h := path_bound hz (line_step hf ht.le) (rate_nonneg N a) k
      have hh := h.trans ((Nat.cast_le.mpr
        (heights_mono (line f t) (rate N a) hk')).trans hc)
      have hq : rate N a * k ≤ (N:ℝ)^a :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show k ≤ N by omega))
          (rate_nonneg N a)).trans_eq (div_mul_cancel₀ _ hp.ne')
      have ht' : |line f t k| = |(tally f k:ℝ)| := by rw [line,abs_mul,ht,one_mul]
      rw [← ht']
      change |line f t k| + line f t k ≤ _
      rcases le_total 0 (line f t k) with hp'|hn'
      · rw [abs_of_nonneg hp']
        linarith only [hh,hq]
      · rw [abs_of_nonpos hn',neg_add_cancel]
        positivity
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he : ((Icc 1 (N-1)).card:ℝ) ≤ N := Nat.cast_le.mpr (by rw [Nat.card_Icc];omega)
      exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*(N:ℝ)^a)).trans_eq
        (by ring)

end TrackGate

#print axioms TrackGate.rate_nonneg
#print axioms TrackGate.area_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem few_of_prefix {f : ℕ → ℤ} (h0 : f 0 = 0) (h : PrefixPower f (1/2)) :
    few f := by
  intro a ha L
  obtain ⟨p,hp,hpa⟩ := exists_between ha
  obtain ⟨K,hK,hf⟩ := h p hp
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hpa)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,hL,hn⟩ := ((ht.eventually (eventually_ge_atTop K)).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  change K ≤ (N:ℝ)^(a-p) at hN
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hL,1,abs_one,?_⟩
  refine (Nat.cast_le.mpr (records_le h0 (rate_nonneg N a) ?_)).trans
      (Nat.floor_le (show 0 ≤ (N:ℝ)^a by positivity))
  intro k hk
  have hr : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N from hk)
  refine (le_abs_self _).trans ((hf k).trans ?_)
  calc
    _ ≤ (N:ℝ)^(a-p)*(N:ℝ)^p :=
      mul_le_mul hN (Real.rpow_le_rpow (by positivity) hr (by linarith))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel]

theorem sparse_of_few {f : ℕ → ℤ} (h0 : f 0 = 0) (hf : ∀ k, |(f k:ℝ)| ≤ 1)
    (h : few f) (a : ℝ) (ha : 1/2 < a) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ ∃ t : ℝ, |t| ≤ 1 ∧ area f t N ≤ (N:ℝ)^(a+1) := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((ht.eventually
    (eventually_ge_atTop 4)).and (eventually_ge_atTop 1)).and (eventually_ge_atTop L))
  obtain ⟨N,hN,t,h1,hw⟩ := h b hb K
  obtain ⟨⟨h4,hn⟩,hl⟩ := hK N hN
  change 4 ≤ (N:ℝ)^(a-b) at h4
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  refine ⟨N,hl,t,h1.le,(area_le h0 hf hn h1 hw).trans ?_⟩
  calc
    _ ≤ (N:ℝ)^(a-b)*N*(N:ℝ)^b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hp.le) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add_one hp.ne',← Real.rpow_add hp,show a-b+1+b=a+1 by ring]

end TrackGate

#print axioms TrackGate.few_of_prefix
#print axioms TrackGate.sparse_of_few
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem W_iff_few_mu : W ↔ few (fun n => μ n) := by
  constructor
  · intro hw
    exact few_of_prefix (by simp) (mertens_power le_rfl (by norm_num)
      (right_of_RH (RH_of_W hw)))
  · intro h
    apply W_iff_side.mpr
    exact sparse_of_few (by simp) (fun k => by exact_mod_cast abs_moebius_le_one (n := k)) h

theorem W_iff_few_L : W ↔ few (fun n => liouville n) := by
  constructor
  · intro hw
    exact few_of_prefix (by simp) (RawGate.W_iff_liouville.mp hw)
  · intro h
    apply RawGate.W_iff_sparseL.mpr
    intro a ha L
    obtain ⟨N,hN,t,ht,hb⟩ := sparse_of_few (by simp) liouville_abs h a ha L
    refine ⟨N,hN,t,ht,?_⟩
    simpa only [RawGate.budget,RawGate.partialL_range,area,tally] using hb

theorem few_mu_iff_RH : few (fun n => μ n) ↔ RiemannHypothesis :=
  W_iff_few_mu.symm.trans W_iff_RH

theorem few_L_iff_RH : few (fun n => liouville n) ↔ RiemannHypothesis :=
  W_iff_few_L.symm.trans W_iff_RH

#check W_iff_few_mu
#check W_iff_few_L
#check few_mu_iff_RH
#check few_L_iff_RH

end TrackGate

#print axioms TrackGate.W_iff_few_mu
#print axioms TrackGate.W_iff_few_L
#print axioms TrackGate.few_mu_iff_RH
#print axioms TrackGate.few_L_iff_RH
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

def pays (u c : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ n ∈ Icc 1 N, 0 ≤ c n) ∧
  ∀ n ∈ Icc 1 N, ∃ k : ℕ, k < n ∧ u n - u k ≤ c n * ((n:ℝ)-k)

def light (f : ℕ → ℤ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ (t : ℝ) (c : ℕ → ℝ), |t| = 1 ∧ pays (line f t) c N ∧
      (∑ k ∈ Icc 1 N, c k) ≤ (N:ℝ)^e

theorem record_charge {u c : ℕ → ℝ} {N : ℕ} (hc : pays u c N) (q : ℝ) :
    ((heights u q N).card:ℝ)*q ≤ ∑ k ∈ Icc 1 N, c k := by
  have hi : heights u q N ⊆ Icc 1 N := fun k hk => by
    obtain ⟨hk1,hk2,_⟩ := mem_heights.mp hk
    exact mem_Icc.mpr ⟨hk2,hk1.le⟩
  calc
    _ = ∑ _k ∈ heights u q N, q := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ heights u q N, c k := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨k,hk,h⟩ := hc.2 n (hi hn)
      apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)-k from sub_pos.mpr (Nat.cast_lt.mpr hk))
      linarith only [(mem_heights.mp hn).2.2 k hk,h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi fun n hn _ => hc.1 n hn

theorem few_of_light {f : ℕ → ℤ} (h : light f) : few f := by
  intro a ha L
  obtain ⟨N,hN,t,c,ht,hc,he⟩ := h (2*a-1) (by linarith) (max 1 L)
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
  have hr : 0 < rate N a := by unfold rate; positivity
  refine ⟨N,(le_max_right _ _).trans hN,t,ht,le_of_mul_le_mul_right ?_ hr⟩
  refine (record_charge hc _).trans (he.trans_eq ?_)
  rw [rate,← mul_div_assoc,← Real.rpow_add hp,← Real.rpow_sub_one hp.ne']
  congr 1
  ring

end TrackGate

#print axioms TrackGate.record_charge
#print axioms TrackGate.few_of_light
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

def level (u : ℕ → ℝ) (n : ℕ) : ℝ := (heights u 0 (n+1)).card

def fee (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((level u n)^2 - (level u (n-1))^2)/n

theorem level_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ level u n := Nat.cast_nonneg _

theorem level_zero (u : ℕ → ℝ) : level u 0 = 0 := by
  have h : heights u 0 1 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨h1,h2,_⟩ := mem_heights.mp hk
    omega
  simp [level,h]

theorem fee_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ fee u n := by
  have h : level u (n-1) ≤ level u n :=
    Nat.cast_le.mpr (heights_mono u 0 (by omega))
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (level_nonneg _ _) h 2)) (Nat.cast_nonneg _)

theorem fee_pays {u : ℕ → ℝ} (h0 : u 0 = 0) (hu : ∀ k, u (k+1) ≤ u k+1)
    (N : ℕ) : pays u (fee u) N := by
  refine ⟨fun k _ => fee_nonneg u k,fun n hn => ?_⟩
  have hp : 0 < n := (mem_Icc.mp hn).1
  by_cases hr : ridge u 0 n
  · have he : level u n = level u (n-1)+1 := by
      unfold level
      rw [Nat.sub_add_cancel hp,heights_succ hp hr,Nat.cast_add,Nat.cast_one]
    have h : u n ≤ level u n := by
      simpa only [level,zero_mul,sub_zero] using path_bound h0 hu (le_refl (0:ℝ)) n
    refine ⟨0,hp,?_⟩
    rw [h0,Nat.cast_zero,sub_zero,sub_zero,fee,div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr hp.ne'),he]
    rw [he] at h
    nlinarith only [h,level_nonneg u (n-1)]
  · unfold ridge at hr
    push Not at hr
    obtain ⟨k,hk,h⟩ := hr
    simp only [zero_mul,sub_zero] at h
    exact ⟨k,hk,(sub_nonpos.mpr h).trans (mul_nonneg (fee_nonneg _ _)
      (sub_nonneg.mpr (Nat.cast_le.mpr hk.le)))⟩

end TrackGate

#print axioms TrackGate.level_nonneg
#print axioms TrackGate.level_zero
#print axioms TrackGate.fee_nonneg
#print axioms TrackGate.fee_pays
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem fee_sum (u : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Icc 1 N, fee u k) = (level u N)^2/((N:ℝ)+1) +
      ∑ k ∈ Icc 1 N, (level u k)^2 / ((k:ℝ)*(k+1)) := by
  induction N with
  | zero => simp [level_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_Icc_succ_top (by omega : 1 ≤ n+1),
      ih,fee,Nat.add_sub_cancel,Nat.cast_succ]
    have h : (0:ℝ) < (n:ℝ)+1 := by positivity
    have h' : (0:ℝ) < (n:ℝ)+1+1 := by positivity
    field_simp
    ring

theorem level_le {f : ℕ → ℤ} (h0 : f 0 = 0) {K p : ℝ} (hk : 0 < K) (hp : 0 < p)
    (h : ∀ n, |(tally f n:ℝ)| ≤ K*((n:ℝ)+1)^p) (n : ℕ) :
    level (line f 1) n ≤ K*((n:ℝ)+1)^p := by
  refine (Nat.cast_le.mpr (records_le h0 le_rfl ?_)).trans
    (Nat.floor_le (show 0 ≤ K*((n:ℝ)+1)^p by positivity))
  intro i hi
  have hh : (i:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  exact (le_abs_self _).trans ((h i).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) hp.le) hk.le))

end TrackGate

#print axioms TrackGate.fee_sum
#print axioms TrackGate.level_le
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem record_major {u : ℕ → ℝ} {n N : ℕ} (hn : 1 ≤ n) (hu : n ≤ N) {p q K : ℝ}
    (hk : 0 < K) (hp : 1/2 < p) (hq : p < q)
    (hf : level u n ≤ K*((n:ℝ)+1)^p) :
    level u n^2 / ((n:ℝ)*(n+1)) ≤
      (K*(2:ℝ)^p)^2 * (N:ℝ)^(2*q-1) * (1/(n:ℝ)^(1+2*(q-p))) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx := zero_lt_one.trans_le h1
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hu
  have he : level u n ≤ K*(2:ℝ)^p*(n:ℝ)^p := by
    rw [mul_assoc,← Real.mul_rpow (by norm_num) hx.le]
    exact hf.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hk.le)
  calc
    _ ≤ (K*(2:ℝ)^p*(n:ℝ)^p)^2 / (n:ℝ)^2 := by
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (level_nonneg u n) he 2)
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

theorem endpoint {u : ℕ → ℝ} {N : ℕ} (hn : 1 ≤ N) {p q K : ℝ}
    (hk : 0 < K) (hp : 1/2 < p) (hq : p < q)
    (hf : level u N ≤ K*((N:ℝ)+1)^p) :
    (level u N)^2 / ((N:ℝ)+1) ≤ (K*(2:ℝ)^p)^2 * (N:ℝ)^(2*q-1) := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hx := zero_lt_one.trans_le h1
  have hh : (N:ℝ) ≤ (N:ℝ)^(1+2*(q-p)) :=
    (Real.rpow_one (N:ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  calc
    _ = (level u N)^2 / ((N:ℝ)*(N+1)) * N := by field_simp
    _ ≤ (K*(2:ℝ)^p)^2 * (N:ℝ)^(2*q-1) * (1/(N:ℝ)^(1+2*(q-p))) * N :=
      mul_le_mul_of_nonneg_right (record_major hn le_rfl hk hp hq hf) hx.le
    _ ≤ _ := by
      rw [mul_assoc,one_div,inv_mul_eq_div]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (hx.trans_le hh)).mpr hh)

end TrackGate

#print axioms TrackGate.record_major
#print axioms TrackGate.endpoint
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem light_of_prefix {f : ℕ → ℤ} (h0 : f 0 = 0) (hf : ∀ k, |(f k:ℝ)| ≤ 1)
    (h : PrefixPower f (1/2)) : light f := by
  intro e he L
  let a : ℝ := (e+1)/2
  have ha : 1/2 < a := by unfold a; linarith
  obtain ⟨q,hq,haq⟩ := exists_between ha
  obtain ⟨p,hp,hpq⟩ := exists_between hq
  obtain ⟨K,hK,hf'⟩ := h p hp
  let g (k : ℕ) := 1/(k:ℝ)^(1+2*(q-p))
  have hs : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  let C := (K*(2:ℝ)^p)^2
  have hc : 0 ≤ C := sq_nonneg _
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 2*(a-q))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,hL,hn⟩ := ((ht.eventually (eventually_ge_atTop (C * (1+∑' k, g k)))).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop 1))).exists
  change C * (1+∑' k, g k) ≤ (N:ℝ)^(2*(a-q)) at hN
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hz : line f 1 0 = 0 := by simp [line,tally,h0]
  refine ⟨N,hL,1,fee (line f 1),abs_one,fee_pays hz (line_step hf (by norm_num)) N,?_⟩
  have hlev := level_le h0 hK (by linarith : 0 < p) hf'
  rw [fee_sum]
  calc
    _ ≤ C * (N:ℝ)^(2*q-1) + ∑ k ∈ Icc 1 N, C * (N:ℝ)^(2*q-1)*g k := by
      refine add_le_add (endpoint hn hK hp hpq (hlev N)) (sum_le_sum fun k hk => ?_)
      exact record_major (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hK hp hpq (hlev k)
    _ ≤ C * (N:ℝ)^(2*q-1) + C * (N:ℝ)^(2*q-1) * (∑' k, g k) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun k _ => by unfold g; positivity)) (by positivity))
    _ = C * (1+∑' k, g k) * (N:ℝ)^(2*q-1) := by ring
    _ ≤ (N:ℝ)^(2*(a-q)) * (N:ℝ)^(2*q-1) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [← Real.rpow_add hx,show 2*(a-q)+(2*q-1)=e by unfold a;ring]

end TrackGate

#print axioms TrackGate.light_of_prefix
end RoundTwo
end

noncomputable section
namespace RoundTwo
open Finset Filter ArithmeticFunction ShortGate

open scoped ArithmeticFunction.Moebius

namespace TrackGate

theorem W_iff_light_mu : W ↔ light (fun n => μ n) :=
  ⟨fun hw => light_of_prefix (by simp)
    (fun k => by exact_mod_cast abs_moebius_le_one (n := k))
    (mertens_power le_rfl (by norm_num) (right_of_RH (RH_of_W hw))),
    fun h => W_iff_few_mu.mpr (few_of_light h)⟩

theorem W_iff_light_L : W ↔ light (fun n => liouville n) :=
  ⟨fun hw => light_of_prefix (by simp) liouville_abs (RawGate.W_iff_liouville.mp hw),
    fun h => W_iff_few_L.mpr (few_of_light h)⟩

theorem light_mu_iff_RH : light (fun n => μ n) ↔ RiemannHypothesis :=
  W_iff_light_mu.symm.trans W_iff_RH

theorem light_L_iff_RH : light (fun n => liouville n) ↔ RiemannHypothesis :=
  W_iff_light_L.symm.trans W_iff_RH

#check light
#check W_iff_light_mu
#check W_iff_light_L
#check light_mu_iff_RH
#check light_L_iff_RH

end TrackGate

#print axioms TrackGate.W_iff_light_mu
#print axioms TrackGate.W_iff_light_L
#print axioms TrackGate.light_mu_iff_RH
#print axioms TrackGate.light_L_iff_RH
end RoundTwo
end
