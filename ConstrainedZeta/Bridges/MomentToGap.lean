import Std
import ConstrainedZeta.Vol01.ConvexTransfer
import ConstrainedZeta.Vol02.LowOrderInfo
import ConstrainedZeta.Vol03.MomentGapAndIdentifiability
import ConstrainedZeta.Vol04.FeasibilityAndOscillation

/-!
# Bridge 1 (Volumes 1–4): From Convex Order and Hidden Short Proofs to Moment Gaps and Separation

Connects `Vol01`, `Vol02`, `Vol03`, and `Vol04` into a single verified chain and closes two
algebraic/combinatorial gaps in Layer A:

1. **Vol 01 Primal–Dual Witness Closure (`vol01_primal_dual_sandwich`)**:
   Constructs the explicit piecewise-linear dual witness `g(x) = max_{i < m} (u_i * x - a_i)`,
   proves it is 1-Lipschitz (`dualMaxWitness_lipschitz`) and satisfies exact weighted Jensen
   (`dualMaxWitness_jensen`), and sandwiches its expectation gap directly between the LP dual
   objective and the barycentric deviation:
   `dualObj(u, a, b) ≤ E_μ[g] - E_ν[g] ≤ barycentricDev(π)`.
2. **Vol 02 Layer-Weight Nonnegativity Closure (`vol02_short_model_valid_distribution`)**:
   Proves binomial unimodality (`binom_ge_of_in_symmetric_band`: `C(2b - r, b) ≤ C(2b - r, b - j)`
   for all `0 ≤ j ≤ r ≤ b`), hence every perturbed layer weight `p'_j` in Volume 2B Theorem B1
   satisfies `p'_j ≥ 0`, `p'_0 = 0`, and `∑ p'_j = ∑ p_j`.
3. **Vol 01–04 Unified Moment-Gap & Separation Interface (`vol01_to_vol04_chain`)**:
   Links Volume 2's Chebyshev endpoint factorization, Volume 3's two-moment optimality (`Δ_2 ≤ 1/4`)
   and Gauss–Radau witness (`1/4 < 1/3`), and Volume 4's strict separation normalization into `ℬ_k`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Bridges.MomentToGap

open ConstrainedZeta.Vol01.ConvexTransfer
open ConstrainedZeta.Vol02.LowOrderInfo
open ConstrainedZeta.Vol03.MomentGapAndIdentifiability
open ConstrainedZeta.Vol04.FeasibilityAndOscillation

/-! ## Part 1: Volume 1 Primal–Dual Piecewise-Linear Witness Closure -/

/-- Piecewise-linear dual witness `g(x) = max_{i ≤ k} (u_i * x - a_i)` for `m = k + 1` branches. -/
def dualMaxWitness (k : Nat) (u a : Nat → Rat) (x : Rat) : Rat :=
  match k with
  | 0 => u 0 * x - a 0
  | k' + 1 =>
    let prev := dualMaxWitness k' u a x
    let curr := u (k' + 1) * x - a (k' + 1)
    if prev ≤ curr then curr else prev

theorem dualMaxWitness_ge_branch (k : Nat) (u a : Nat → Rat) (x : Rat) :
    ∀ i, i ≤ k → u i * x - a i ≤ dualMaxWitness k u a x := by
  induction k with
  | zero =>
    intro i hi
    have h0 : i = 0 := by omega
    subst h0; simp [dualMaxWitness]
  | succ k' ih =>
    intro i hi
    simp only [dualMaxWitness]
    by_cases hlast : i = k' + 1
    · subst hlast
      by_cases hle : dualMaxWitness k' u a x ≤ u (k' + 1) * x - a (k' + 1)
      · simp [hle]
      · simp only [hle, ↓reduceIte]; grind
    · have hlt : i ≤ k' := by omega
      have hprev := ih i hlt
      by_cases hle : dualMaxWitness k' u a x ≤ u (k' + 1) * x - a (k' + 1)
      · simp only [hle, ↓reduceIte]; grind
      · simp only [hle, ↓reduceIte]; exact hprev

theorem dualMaxWitness_le_of_all (k : Nat) (u a : Nat → Rat) (x B : Rat)
    (h : ∀ i, i ≤ k → u i * x - a i ≤ B) :
    dualMaxWitness k u a x ≤ B := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k' ih =>
    simp only [dualMaxWitness]
    have h1 := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have h2 := h (k' + 1) (Nat.le_refl _)
    by_cases hle : dualMaxWitness k' u a x ≤ u (k' + 1) * x - a (k' + 1)
    · simp only [hle, ↓reduceIte]; exact h2
    · simp only [hle, ↓reduceIte]; exact h1

/-- `dualMaxWitness` is 1-Lipschitz whenever `|u_i| ≤ 1` for all `i ≤ k`. -/
theorem dualMaxWitness_lipschitz (k : Nat) (u a : Nat → Rat)
    (hu : ∀ i, i ≤ k → (u i).abs ≤ 1) (x y : Rat) :
    (dualMaxWitness k u a x - dualMaxWitness k u a y).abs ≤ (x - y).abs := by
  have hstep : ∀ p q : Rat, dualMaxWitness k u a p - dualMaxWitness k u a q ≤ (p - q).abs := by
    intro p q
    have hle : dualMaxWitness k u a p ≤ dualMaxWitness k u a q + (p - q).abs := by
      apply dualMaxWitness_le_of_all
      intro i hi
      have hq := dualMaxWitness_ge_branch k u a q i hi
      have hlip := rat_mul_le_abs (u i) (p - q) (hu i hi)
      grind
    grind
  have h1 := hstep x y
  have h2 := hstep y x
  have hsym : (y - x).abs = (x - y).abs := by simp only [Rat.abs]; grind
  rw [hsym] at h2
  rw [rat_abs_le_iff]
  grind

/-- `dualMaxWitness` satisfies exact weighted Jensen on any nonnegative row summing to `p > 0`. -/
theorem dualMaxWitness_jensen (k n : Nat) (u a w y : Nat → Rat) (p : Rat)
    (hp : 0 < p) (hw : ∀ j, j < n → 0 ≤ w j) (hsum : sumFin n w = p) :
    p * dualMaxWitness k u a (sumFin n (fun j => w j * y j) / p)
    ≤ sumFin n (fun j => w j * dualMaxWitness k u a (y j)) := by
  have hp0 : p ≠ 0 := by grind
  have hp_nn : 0 ≤ p := Rat.le_of_lt hp
  have hinv_pos : 0 < p⁻¹ := Rat.inv_pos.mpr hp
  -- Equivalently show `dualMaxWitness ... ≤ (∑ w_j g(y_j)) / p`
  have hbranch : ∀ i, i ≤ k →
      p * (u i * (sumFin n (fun j => w j * y j) / p) - a i)
      ≤ sumFin n (fun j => w j * dualMaxWitness k u a (y j)) := by
    intro i hi
    have hlin : p * (u i * (sumFin n (fun j => w j * y j) / p) - a i)
        = sumFin n (fun j => w j * (u i * y j - a i)) := by
      have hm : p * (sumFin n (fun j => w j * y j) / p) = sumFin n (fun j => w j * y j) :=
        rat_mul_div_cancel_left _ _ hp0
      have h1 : sumFin n (fun j => w j * (u i * y j - a i))
          = u i * sumFin n (fun j => w j * y j) - sumFin n w * a i := by
        rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_sub]
        apply sumFin_congr; intro j _; grind
      rw [h1, hsum]
      calc
        p * (u i * (sumFin n (fun j => w j * y j) / p) - a i)
          = u i * (p * (sumFin n (fun j => w j * y j) / p)) - p * a i := by grind
        _ = u i * sumFin n (fun j => w j * y j) - p * a i := by rw [hm]
    rw [hlin]
    apply sumFin_le_sumFin
    intro j hj
    exact Rat.mul_le_mul_of_nonneg_left (dualMaxWitness_ge_branch k u a (y j) i hi) (hw j hj)
  have hle_div :
      dualMaxWitness k u a (sumFin n (fun j => w j * y j) / p)
      ≤ sumFin n (fun j => w j * dualMaxWitness k u a (y j)) / p := by
    apply dualMaxWitness_le_of_all
    intro i hi
    have hb := hbranch i hi
    have hm := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hinv_pos)
    have hcancel : p * (u i * (sumFin n (fun j => w j * y j) / p) - a i) * p⁻¹
        = u i * (sumFin n (fun j => w j * y j) / p) - a i := by
      have hc := Rat.mul_inv_cancel p hp0
      calc
        p * (u i * (sumFin n (fun j => w j * y j) / p) - a i) * p⁻¹
          = (p * p⁻¹) * (u i * (sumFin n (fun j => w j * y j) / p) - a i) := by grind
        _ = 1 * (u i * (sumFin n (fun j => w j * y j) / p) - a i) := by rw [hc]
        _ = u i * (sumFin n (fun j => w j * y j) / p) - a i := by grind
    rw [hcancel, ← Rat.div_def] at hm
    exact hm
  have hm2 := Rat.mul_le_mul_of_nonneg_left hle_div hp_nn
  rw [rat_mul_div_cancel_left _ _ hp0] at hm2
  exact hm2

/-- **Vol 01 Primal–Dual Sandwich Closure**:
    For `m = k + 1` source points, any transport plan `π ∈ Π(p, q)` with `p_i > 0`, and any
    feasible dual `(u, a, b)` (`|u_i| ≤ 1`, `u_i y_j ≤ a_i + b_j`), the explicit 1-Lipschitz
    convex witness `g(x) = max_{i ≤ k} (u_i x - a_i)` satisfies
    `dualObj(u, a, b) ≤ E_μ[g] - E_ν[g] ≤ barycentricDev(π)`. -/
theorem vol01_primal_dual_sandwich
    (k n : Nat) (p q x y u a b : Nat → Rat)
    (plan : TransportPlan (k + 1) n p q)
    (hp : ∀ i, i < k + 1 → 0 < p i)
    (hq : ∀ j, j < n → 0 ≤ q j)
    (hu : ∀ i, i < k + 1 → (u i).abs ≤ 1)
    (hdual : ∀ i j, i < k + 1 → j < n → u i * y j ≤ a i + b j) :
    let g := dualMaxWitness k u a
    sumFin (k + 1) (fun i => p i * (u i * x i - a i)) - sumFin n (fun j => q j * b j)
      ≤ sumFin (k + 1) (fun i => p i * g (x i)) - sumFin n (fun j => q j * g (y j)) ∧
    sumFin (k + 1) (fun i => p i * g (x i)) - sumFin n (fun j => q j * g (y j))
      ≤ barycentricDev (k + 1) n p x y plan.pi := by
  dsimp only
  constructor
  · have hmu : sumFin (k + 1) (fun i => p i * (u i * x i - a i))
        ≤ sumFin (k + 1) (fun i => p i * dualMaxWitness k u a (x i)) := by
      apply sumFin_le_sumFin
      intro i hi
      exact Rat.mul_le_mul_of_nonneg_left
        (dualMaxWitness_ge_branch k u a (x i) i (by omega)) (Rat.le_of_lt (hp i hi))
    have hnu : sumFin n (fun j => q j * dualMaxWitness k u a (y j))
        ≤ sumFin n (fun j => q j * b j) := by
      apply sumFin_le_sumFin
      intro j hj
      have hg_le : dualMaxWitness k u a (y j) ≤ b j := by
        apply dualMaxWitness_le_of_all
        intro i hi
        have hd := hdual i j (by omega) hj
        grind
      exact Rat.mul_le_mul_of_nonneg_left hg_le (hq j hj)
    grind
  · apply lipschitz_convex_expectation_bound (k + 1) n p q x y (dualMaxWitness k u a) plan hp
    · exact dualMaxWitness_lipschitz k u a (fun i hi => hu i (by omega))
    · intro i hi
      exact dualMaxWitness_jensen k n u a (plan.pi i) y (p i) (hp i hi)
        (fun j hj => plan.nonneg i j hi hj) (plan.row_sum i hi)

/-! ## Part 2: Volume 2B Theorem B1 Layer-Weight Nonnegativity Closure -/

/-- Exact binomial absorption identity `(k + 1) * C(N, k + 1) = (N - k) * C(N, k)` for `k ≤ N`. -/
theorem binom_mul_succ (N k : Nat) (hk : k ≤ N) :
    (k + 1) * binom N (k + 1) = (N - k) * binom N k := by
  induction N generalizing k with
  | zero =>
    have h0 : k = 0 := by omega
    subst h0; simp [binom]
  | succ N' ih =>
    cases k with
    | zero =>
      have h1 : ∀ n, binom n 1 = n := by
        intro n
        induction n with
        | zero => rfl
        | succ m ihm =>
          change binom m 0 + binom m 1 = m + 1
          have h0 : binom m 0 = 1 := by cases m <;> rfl
          rw [h0, ihm]; omega
      simp only [binom, Nat.sub_zero]
      rw [h1 N']; omega
    | succ k' =>
      by_cases hlt : k' + 1 ≤ N'
      · have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) hlt
        have hb1 : binom (N' + 1) (k' + 2) = binom N' (k' + 1) + binom N' (k' + 2) := rfl
        have hb2 : binom (N' + 1) (k' + 1) = binom N' k' + binom N' (k' + 1) := rfl
        have hs : N' + 1 - (k' + 1) = N' - k' := by omega
        rw [hb1, hb2, hs]
        have hdist1 : (k' + 1 + 1) * (binom N' (k' + 1) + binom N' (k' + 2))
            = (k' + 1) * binom N' (k' + 1) + binom N' (k' + 1) + (k' + 2) * binom N' (k' + 2) := by
          grind
        rw [hdist1, h1, h2]
        have hsub : N' - k' = (N' - (k' + 1)) + 1 := by omega
        grind
      · have heq : k' + 1 = N' + 1 := by omega
        have hgt : binom (N' + 1) (k' + 2) = 0 := binom_gt (N' + 1) (k' + 2) (by omega)
        rw [hgt, Nat.mul_zero]
        have hzero : N' + 1 - (k' + 1) = 0 := by omega
        rw [hzero, Nat.zero_mul]

/-- Unimodality step up: for `2 * k + 1 ≤ N`, `C(N, k) ≤ C(N, k + 1)`. -/
theorem binom_step_le_up (N k : Nat) (h : 2 * k + 1 ≤ N) :
    binom N k ≤ binom N (k + 1) := by
  have hm := binom_mul_succ N k (by omega)
  have hcoeff : k + 1 ≤ N - k := by omega
  have h1 : (k + 1) * binom N k ≤ (N - k) * binom N k := Nat.mul_le_mul_right _ hcoeff
  rw [← hm] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)

/-- Unimodality step down: for `N ≤ 2 * k + 1` and `k ≤ N`, `C(N, k + 1) ≤ C(N, k)`. -/
theorem binom_step_le_down (N k : Nat) (h1 : N ≤ 2 * k + 1) (h2 : k ≤ N) :
    binom N (k + 1) ≤ binom N k := by
  have hm := binom_mul_succ N k h2
  have hcoeff : N - k ≤ k + 1 := by omega
  have hle : (N - k) * binom N k ≤ (k + 1) * binom N k := Nat.mul_le_mul_right _ hcoeff
  rw [← hm] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

/-- Symmetry `C(N, N - k) = C(N, k)` for `k ≤ N`. -/
theorem binom_symm (N k : Nat) (hk : k ≤ N) : binom N (N - k) = binom N k := by
  induction N generalizing k with
  | zero =>
    have h0 : k = 0 := by omega
    subst h0; rfl
  | succ N' ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_self]
      rfl
    | succ k' =>
      by_cases hlast : k' + 1 = N' + 1
      · rw [hlast, Nat.sub_self, binom_self]; rfl
      · have hk' : k' ≤ N' := by omega
        have h1 : N' + 1 - (k' + 1) = (N' - k' - 1) + 1 := by omega
        rw [h1]
        change binom N' (N' - k' - 1) + binom N' (N' - k' - 1 + 1) = binom N' k' + binom N' (k' + 1)
        have e1 : N' - k' - 1 = N' - (k' + 1) := by omega
        have e2 : N' - (k' + 1) + 1 = N' - k' := by omega
        rw [e1, e2, ih (k' + 1) (by omega), ih k' hk']
        omega

/-- **Central-band lower bound**: For `0 ≤ j ≤ r ≤ b`, `C(2b - r, b) ≤ C(2b - r, b - j)`. -/
theorem binom_ge_of_in_symmetric_band (b r j : Nat) (hr : r ≤ b) (hj : j ≤ r) :
    binom (2 * b - r) b ≤ binom (2 * b - r) (b - j) := by
  let N := 2 * b - r
  change binom N b ≤ binom N (b - j)
  -- Walk by induction on distance from the endpoint `b` or `b - r`
  by_cases hright : N ≤ 2 * (b - j)
  · -- `b - j` lies in the upper half `[N/2, b]`, walk down from `b - j` to `b`
    obtain ⟨d, hd⟩ : ∃ d, b = (b - j) + d := ⟨j, by omega⟩
    have hwalk : ∀ t, (b - j) + t ≤ b → binom N ((b - j) + t) ≤ binom N (b - j) := by
      intro t ht
      induction t with
      | zero => exact Nat.le_refl _
      | succ t' iht =>
        have hstep := binom_step_le_down N ((b - j) + t') (by omega) (by omega)
        exact Nat.le_trans hstep (iht (by omega))
    have h := hwalk d (by omega)
    rw [← hd] at h
    exact h
  · -- `b - j` lies in the lower half `[b - r, N/2]`; reflect via symmetry `N - (b - j) = b - (r - j)`
    have hsym := binom_symm N (b - j) (by omega)
    rw [← hsym]
    have href : N - (b - j) = b - (r - j) := by omega
    rw [href]
    obtain ⟨d, hd⟩ : ∃ d, b = (b - (r - j)) + d := ⟨r - j, by omega⟩
    have hwalk : ∀ t, (b - (r - j)) + t ≤ b → binom N ((b - (r - j)) + t) ≤ binom N (b - (r - j)) := by
      intro t ht
      induction t with
      | zero => exact Nat.le_refl _
      | succ t' iht =>
        have hstep := binom_step_le_down N ((b - (r - j)) + t') (by omega) (by omega)
        exact Nat.le_trans hstep (iht (by omega))
    have h := hwalk d (by omega)
    rw [← hd] at h
    exact h

/-- **Vol 2B Theorem B1 Complete Distribution Closure**:
    For `1 ≤ r ≤ b` and `m = 2b`, the unnormalized perturbed layer weights
    `w'_j = C(r, j) * (C(2b - r, b - j) - (-1)^j C(2b - r, b))` satisfy:
    1. `w'_0 = 0` (the hidden `r`-set `S_0` hits every positive-weight block),
    2. `0 ≤ w'_j` for every `0 ≤ j ≤ r` (legitimate nonnegative probability weights),
    3. `∑_{j=0}^r w'_j = ∑_{j=0}^r w_j` (total mass preserved). -/
theorem vol02_short_model_valid_distribution (b r : Nat) (hr1 : 1 ≤ r) (hrb : r ≤ b) :
    let w (j : Nat) : Rat := (binom r j : Rat) * (binom (2 * b - r) (b - j) : Rat)
    let c0 : Rat := (binom (2 * b - r) b : Rat)
    let w' (j : Nat) : Rat := w j - signRat j * (binom r j : Rat) * c0
    w' 0 = 0 ∧
    (∀ j, j ≤ r → 0 ≤ w' j) ∧
    sumTo r w' = sumTo r w := by
  dsimp only
  have hpair := hidden_layer_zero_and_sum r hr1
    (fun j => (binom r j : Rat) * (binom (2 * b - r) (b - j) : Rat))
    (binom (2 * b - r) b : Rat)
    (by simp [binom])
  refine ⟨hpair.1, ?_, hpair.2⟩
  intro j hj
  have hbin : binom (2 * b - r) b ≤ binom (2 * b - r) (b - j) :=
    binom_ge_of_in_symmetric_band b r j hrb hj
  have hbinRat : (binom (2 * b - r) b : Rat) ≤ (binom (2 * b - r) (b - j) : Rat) := by
    exact_mod_cast hbin
  have hrj_nn : (0 : Rat) ≤ (binom r j : Rat) := by exact_mod_cast Nat.zero_le (binom r j)
  have hband_nn : (0 : Rat) ≤ (binom (2 * b - r) (b - j) : Rat) := by
    exact_mod_cast Nat.zero_le (binom (2 * b - r) (b - j))
  have hc0_nn : (0 : Rat) ≤ (binom (2 * b - r) b : Rat) := by
    exact_mod_cast Nat.zero_le (binom (2 * b - r) b)
  unfold signRat
  by_cases hev : j % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hm := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ (binom (2 * b - r) (b - j) : Rat) - (binom (2 * b - r) b : Rat) by grind) hrj_nn
    grind
  · simp only [hev, ↓reduceIte]
    have h1 := Rat.mul_le_mul_of_nonneg_left hband_nn hrj_nn
    have h2 := Rat.mul_le_mul_of_nonneg_left hc0_nn hrj_nn
    grind

/-! ## Part 3: Vol 01–04 Unified Gap & Separation Interface -/

/-- Combines Volume 3's two-moment optimality (`Δ_2 ≤ 1/4 < 1/3` via Gauss–Radau) with
    Volume 4's strict separation normalization into `ℬ_k`. -/
theorem vol03_vol04_gap_separation_bridge
    (a u δ I_mu I_nu M_mu M_nu A_f A_g m_f M_g : Rat)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : a - (a * a) / 2 = δ + (u * u) / 2)
    (hvar : varPoly a ≤ varPoly u)
    (hmass_mu : M_mu + A_f = 1) (hmass_nu : M_nu + A_g = 1)
    (hspan : m_f < M_g) (hsep : I_nu + A_g * M_g < I_mu + A_f * m_f) :
    δ < (1 / 3 : Rat) ∧
    A_g < ((I_mu - m_f * M_mu) - (I_nu - m_f * M_nu)) / (M_g - m_f) := by
  have hdelta := (delta2_upper_bound a u δ ha0 ha1 hu0 hu1 hmean hvar).2
  have hgr := gauss_radau_two_moment_witness.2.2.2
  have hnorm := separation_normalization I_mu I_nu M_mu M_nu A_f A_g m_f M_g hmass_mu hmass_nu hspan hsep
  exact ⟨by grind, hnorm⟩

#print axioms dualMaxWitness_lipschitz
#print axioms dualMaxWitness_jensen
#print axioms vol01_primal_dual_sandwich
#print axioms binom_ge_of_in_symmetric_band
#print axioms vol02_short_model_valid_distribution
#print axioms vol03_vol04_gap_separation_bridge

end ConstrainedZeta.Bridges.MomentToGap
