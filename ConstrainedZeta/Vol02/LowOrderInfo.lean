import Std

/-!
# Volume 2: Continuous Moments, Endpoint Chebyshev Factorization, and Hidden Short Proofs

Formalizes the core algebraic and combinatorial theorems from Volume 2
(`A-连续矩与有限化.md` and `B-低阶信息与短证明.md`) in pure Lean 4.33.1 (`import Std`,
zero `sorry`, zero custom axioms):

1. **Vol 2A — Moment Conversion (`binomial_moment_conversion`)**:
   `(c * (1 - q))^j = c^j * ∑_{i=0}^j (-1)^i * C(j, i) * q^i` for all `j : Nat`.
2. **Vol 2A — Lemma 1 (`chebyshev_odd_endpoint_factorization`, `shifted_endpoint_polynomial_identity`)**:
   For all `k : Nat` and `v : Rat`,
   `1 - T_{2k+1}(v) = (1 - v) * (1 + 2 * ∑_{j=1}^k T_j(v))^2`,
   yielding the shifted endpoint factorization on `[0, B]`.
3. **Vol 2B — Theorem B1 (`altBinomSum_const_zero`, `altBinomSum_pow_zero`, `hidden_layer_zero_and_sum`)**:
   Exact `r`-th finite-difference annihilation of all polynomials of degree `< r`,
   implying that the perturbed layer weights `p'_j` vanish at `j = 0` (making the hidden
   `r`-set `S_0` a valid certificate) while preserving total probability `1` and all
   `k`-wise marginals (`k = r - 1`).
4. **Vol 2B — Corollary B2 (`cor_b2_benchmark_100_4`)**:
   Exact binomial count `C(100, 4) = 3,921,225` and `m / 2 + 1 = 51`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol02.LowOrderInfo

/-! ## Helpers: Binomial coefficients, powers, and finite sums on `Rat` -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rpow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * rpow x n

def signRat (i : Nat) : Rat :=
  if i % 2 = 0 then 1 else -1

def sumTo (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => f 0
  | k + 1 => sumTo k f + f (k + 1)

theorem rpow_zero (x : Rat) : rpow x 0 = 1 := rfl
theorem rpow_succ (x : Rat) (n : Nat) : rpow x (n + 1) = x * rpow x n := rfl

theorem rpow_mul (a b : Rat) (n : Nat) : rpow (a * b) n = rpow a n * rpow b n := by
  induction n with
  | zero => simp [rpow]
  | succ k ih => simp [rpow, ih]; grind

theorem signRat_succ (i : Nat) : signRat (i + 1) = -signRat i := by
  unfold signRat
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem sumTo_succ (n : Nat) (f : Nat → Rat) : sumTo (n + 1) f = sumTo n f + f (n + 1) := rfl

theorem sumTo_add (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumTo, ih]; grind

theorem sumTo_sub (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumTo, ih]; grind

theorem sumTo_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumTo, ih]; grind

theorem sumTo_congr (n : Nat) (f g : Nat → Rat)
    (h : ∀ i, i ≤ n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m
      induction m with
      | zero =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' => rfl
      | succ m' ihm =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' =>
          simp only [binom]
          rw [ihm r' (by omega), ihm (r' + 1) (by omega)]
    simp only [binom, ih, hgt k (k + 1) (Nat.lt_succ_self k)]

theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

/-! ## Vol 2A: Binomial Moment Conversion -/

/-- Exact binomial expansion `(1 - q)^n = ∑_{i=0}^n (-1)^i C(n, i) q^i`. -/
theorem one_sub_rpow_eq_binom_sum (q : Rat) (n : Nat) :
    rpow (1 - q) n = sumTo n (fun i => signRat i * (binom n i : Rat) * rpow q i) := by
  induction n with
  | zero =>
    simp [rpow, sumTo, signRat, binom]
  | succ k ih =>
    rw [rpow_succ, ih]
    -- Expand (1 - q) * S = S - q * S
    have hsplit : (1 - q) * sumTo k (fun i => signRat i * (binom k i : Rat) * rpow q i)
        = sumTo k (fun i => signRat i * (binom k i : Rat) * rpow q i)
        - sumTo k (fun i => q * (signRat i * (binom k i : Rat) * rpow q i)) := by
      rw [sumTo_mul_left]; grind
    rw [hsplit]
    -- Reindex RHS sumTo (k+1) using Pascal's identity
    have hpascal :
        sumTo (k + 1) (fun i => signRat i * (binom (k + 1) i : Rat) * rpow q i)
        = sumTo k (fun i => signRat i * (binom k i : Rat) * rpow q i)
        + sumTo k (fun i => signRat (i + 1) * (binom k i : Rat) * rpow q (i + 1)) := by
      clear ih hsplit
      -- Prove by induction on m ≤ k for the partial sum with Pascal's rule
      suffices hgen : ∀ m, m ≤ k →
          sumTo (m + 1) (fun i => signRat i * (binom (k + 1) i : Rat) * rpow q i)
          = sumTo m (fun i => signRat i * (binom k i : Rat) * rpow q i)
          + sumTo m (fun i => signRat (i + 1) * (binom k i : Rat) * rpow q (i + 1))
          + signRat (m + 1) * (binom k (m + 1) : Rat) * rpow q (m + 1) by
        have h := hgen k (Nat.le_refl k)
        have h0 : binom k (k + 1) = 0 := binom_gt k (k + 1) (Nat.lt_succ_self k)
        rw [h0] at h
        grind
      intro m hm
      induction m with
      | zero =>
        simp only [sumTo, binom, signRat, rpow]
        grind
      | succ m' ihm =>
        have hprev := ihm (Nat.le_of_succ_le hm)
        rw [sumTo_succ (m' + 1), hprev, sumTo_succ m', sumTo_succ m']
        have hp : (binom (k + 1) (m' + 2) : Rat) = (binom k (m' + 1) : Rat) + (binom k (m' + 2) : Rat) := by
          simp only [binom]
          exact Rat.natCast_add (binom k (m' + 1)) (binom k (m' + 2))
        rw [hp]
        grind
    rw [hpascal]
    have hneg :
        sumTo k (fun i => signRat (i + 1) * (binom k i : Rat) * rpow q (i + 1))
        = -sumTo k (fun i => q * (signRat i * (binom k i : Rat) * rpow q i)) := by
      have h1 : sumTo k (fun i => signRat (i + 1) * (binom k i : Rat) * rpow q (i + 1))
          = sumTo k (fun i => (-1 : Rat) * (q * (signRat i * (binom k i : Rat) * rpow q i))) := by
        apply sumTo_congr
        intro i _
        rw [signRat_succ, rpow_succ]
        grind
      rw [h1, sumTo_mul_left]; grind
    rw [hneg]; grind

/-- Volume 2A Section 1: Exact algebraic moment conversion between `q_π` and `f = c(1 - q_π)`. -/
theorem binomial_moment_conversion (c q : Rat) (j : Nat) :
    rpow (c * (1 - q)) j
    = rpow c j * sumTo j (fun i => signRat i * (binom j i : Rat) * rpow q i) := by
  rw [rpow_mul, one_sub_rpow_eq_binom_sum]

/-! ## Vol 2A Lemma 1: Chebyshev Odd-Index Endpoint Factorization -/

/-- Chebyshev polynomials of the first kind `T_n(v)` defined over `Rat`. -/
def cheb : Nat → Rat → Rat
  | 0, _ => 1
  | 1, v => v
  | n + 2, v => 2 * v * cheb (n + 1) v - cheb n v

theorem cheb_zero (v : Rat) : cheb 0 v = 1 := rfl
theorem cheb_one (v : Rat) : cheb 1 v = v := rfl
theorem cheb_add_two (n : Nat) (v : Rat) :
    cheb (n + 2) v = 2 * v * cheb (n + 1) v - cheb n v := rfl

/-- Product-to-sum identity `2 T_a(v) T_b(v) = T_{a+b}(v) + T_{a-b}(v)` for `b ≤ a`. -/
theorem cheb_mul_two (v : Rat) : ∀ (b a : Nat), b ≤ a →
    2 * cheb a v * cheb b v = cheb (a + b) v + cheb (a - b) v := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hba
    match b with
    | 0 =>
      simp [cheb]; grind
    | 1 =>
      cases a with
      | zero => omega
      | succ a' =>
        have h := cheb_add_two a' v
        have heq1 : a' + 1 + 1 = a' + 2 := by omega
        have heq2 : a' + 1 - 1 = a' := by omega
        rw [heq1, heq2, cheb_one, h]; grind
    | k + 2 =>
      have h1 := ih (k + 1) (by omega) a (by omega)
      have h0 := ih k (by omega) a (by omega)
      have hstep := cheb_add_two k v
      rw [hstep]
      have hlin : 2 * cheb a v * (2 * v * cheb (k + 1) v - cheb k v)
          = 2 * v * (2 * cheb a v * cheb (k + 1) v) - (2 * cheb a v * cheb k v) := by grind
      rw [hlin, h1, h0]
      have hplus : cheb (a + (k + 2)) v = 2 * v * cheb (a + (k + 1)) v - cheb (a + k) v := by
        have e1 : a + (k + 2) = (a + k) + 2 := by omega
        have e2 : a + (k + 1) = (a + k) + 1 := by omega
        rw [e1, e2, cheb_add_two]
      have hminus : cheb (a - k) v = 2 * v * cheb (a - (k + 1)) v - cheb (a - (k + 2)) v := by
        have e1 : a - k = (a - (k + 2)) + 2 := by omega
        have e2 : a - (k + 1) = (a - (k + 2)) + 1 := by omega
        rw [e1, e2, cheb_add_two]
      rw [hplus, hminus]
      grind

/-- Partial sum `S_k(v) = 1 + 2 * ∑_{j=1}^k T_j(v)` appearing in Volume 2A Lemma 1. -/
def chebPartialSum (k : Nat) (v : Rat) : Rat :=
  match k with
  | 0 => 1
  | m + 1 => chebPartialSum m v + 2 * cheb (m + 1) v

/-- Telescoping identity `(1 - v) * S_k(v) = T_k(v) - T_{k+1}(v)`. -/
theorem one_sub_mul_chebPartialSum (k : Nat) (v : Rat) :
    (1 - v) * chebPartialSum k v = cheb k v - cheb (k + 1) v := by
  induction k with
  | zero =>
    simp [chebPartialSum, cheb]
  | succ m ih =>
    simp only [chebPartialSum]
    have hstep := cheb_add_two m v
    have hmul : (1 - v) * (chebPartialSum m v + 2 * cheb (m + 1) v)
        = (1 - v) * chebPartialSum m v + 2 * (1 - v) * cheb (m + 1) v := by grind
    rw [hmul, ih]
    grind

/-- **Volume 2A, Lemma 1 (Core Chebyshev Identity)**:
    For every `k : Nat` and `v : Rat`,
    `1 - T_{2k+1}(v) = (1 - v) * (1 + 2 * ∑_{j=1}^k T_j(v))^2`. -/
theorem chebyshev_odd_endpoint_factorization (k : Nat) (v : Rat) :
    1 - cheb (2 * k + 1) v = (1 - v) * (chebPartialSum k v * chebPartialSum k v) := by
  induction k with
  | zero =>
    simp [cheb, chebPartialSum]
  | succ m ih =>
    simp only [chebPartialSum]
    have hexpand :
        (1 - v) * ((chebPartialSum m v + 2 * cheb (m + 1) v)
          * (chebPartialSum m v + 2 * cheb (m + 1) v))
        = (1 - v) * (chebPartialSum m v * chebPartialSum m v)
          + 4 * cheb (m + 1) v * ((1 - v) * chebPartialSum m v + (1 - v) * cheb (m + 1) v) := by
      grind
    rw [hexpand, ← ih, one_sub_mul_chebPartialSum]
    have hmid : 2 * ((cheb m v - cheb (m + 1) v) + (1 - v) * cheb (m + 1) v)
        = cheb m v - cheb (m + 2) v := by
      have h2 := cheb_add_two m v
      grind
    have hprod1 : 2 * cheb (m + 1) v * cheb m v = cheb (2 * m + 1) v + cheb 1 v := by
      have h := cheb_mul_two v m (m + 1) (Nat.le_succ m)
      have e1 : m + 1 + m = 2 * m + 1 := by omega
      have e2 : m + 1 - m = 1 := by omega
      rw [e1, e2] at h; exact h
    have hprod2 : 2 * cheb (m + 2) v * cheb (m + 1) v = cheb (2 * m + 3) v + cheb 1 v := by
      have h := cheb_mul_two v (m + 1) (m + 2) (Nat.le_succ (m + 1))
      have e1 : m + 2 + (m + 1) = 2 * m + 3 := by omega
      have e2 : m + 2 - (m + 1) = 1 := by omega
      rw [e1, e2] at h; exact h
    have h2m3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [h2m3]
    grind

/-- **Volume 2A, Lemma 1 (Shifted Endpoint Polynomial on `[0, B]`)**:
    With `v(x) = (B + δ - 2x) / (B - δ)` and `p(x) = (1 + T_{2k+1}(v(x))) / 2`,
    `1 - p(x) = ((x - δ) / (B - δ)) * S_k(v(x))^2`. -/
theorem shifted_endpoint_polynomial_identity (k : Nat) (δ B x : Rat) (hneq : B - δ ≠ 0) :
    let v := (B + δ - 2 * x) / (B - δ)
    let p := (1 + cheb (2 * k + 1) v) / 2
    1 - p = ((x - δ) / (B - δ)) * (chebPartialSum k v * chebPartialSum k v) := by
  dsimp only
  have h1sub : 1 - (B + δ - 2 * x) / (B - δ) = (2 * (x - δ)) / (B - δ) := by
    have hinv : (B - δ) * (B - δ)⁻¹ = 1 := Rat.mul_inv_cancel (B - δ) hneq
    rw [Rat.div_def, Rat.div_def]
    grind
  have hfact := chebyshev_odd_endpoint_factorization k ((B + δ - 2 * x) / (B - δ))
  rw [h1sub] at hfact
  have hhalf : 1 - (1 + cheb (2 * k + 1) ((B + δ - 2 * x) / (B - δ))) / 2
      = (1 - cheb (2 * k + 1) ((B + δ - 2 * x) / (B - δ))) / 2 := by
    grind [Rat.div_def]
  rw [hhalf, hfact]
  grind [Rat.div_def]

/-! ## Vol 2B Theorem B1: Finite Difference Annihilation & Hidden Short Proofs -/

/-- Alternating binomial sum `∑_{j=0}^r (-1)^j C(r, j) f(j)` (exact `r`-th finite difference). -/
def altBinomSum (r : Nat) (f : Nat → Rat) : Rat :=
  sumTo r (fun j => signRat j * (binom r j : Rat) * f j)

/-- Pascal reduction: `altBinomSum (r+1) f = altBinomSum r f - altBinomSum r (fun j => f (j+1))`. -/
theorem altBinomSum_succ (r : Nat) (f : Nat → Rat) :
    altBinomSum (r + 1) f = altBinomSum r f - altBinomSum r (fun j => f (j + 1)) := by
  unfold altBinomSum
  suffices hgen : ∀ m, m ≤ r →
      sumTo (m + 1) (fun j => signRat j * (binom (r + 1) j : Rat) * f j)
      = sumTo m (fun j => signRat j * (binom r j : Rat) * f j)
      - sumTo m (fun j => signRat j * (binom r j : Rat) * f (j + 1))
      + signRat (m + 1) * (binom r (m + 1) : Rat) * f (m + 1) by
    have h := hgen r (Nat.le_refl r)
    have h0 : binom r (r + 1) = 0 := binom_gt r (r + 1) (Nat.lt_succ_self r)
    rw [h0] at h
    grind
  intro m hm
  induction m with
  | zero =>
    simp only [sumTo, binom, signRat]
    grind
  | succ m' ihm =>
    have hprev := ihm (Nat.le_of_succ_le hm)
    rw [sumTo_succ (m' + 1), hprev, sumTo_succ m', sumTo_succ m']
    have hp : (binom (r + 1) (m' + 2) : Rat) = (binom r (m' + 1) : Rat) + (binom r (m' + 2) : Rat) := by
      simp only [binom]
      exact Rat.natCast_add (binom r (m' + 1)) (binom r (m' + 2))
    rw [hp, signRat_succ (m' + 1)]
    grind

/-- **Vol 2B Theorem B1 (Total Probability Conservation)**:
    For every `r ≥ 1`, `∑_{j=0}^r (-1)^j C(r, j) = 0`. -/
theorem altBinomSum_const_zero (r : Nat) (hr : 1 ≤ r) (c : Rat) :
    altBinomSum r (fun _ => c) = 0 := by
  cases r with
  | zero => omega
  | succ r' =>
    rw [altBinomSum_succ]
    grind

theorem altBinomSum_add (r : Nat) (f g : Nat → Rat) :
    altBinomSum r (fun j => f j + g j) = altBinomSum r f + altBinomSum r g := by
  unfold altBinomSum
  rw [← sumTo_add]
  apply sumTo_congr; intro j _; grind

theorem altBinomSum_mul_left (r : Nat) (c : Rat) (f : Nat → Rat) :
    altBinomSum r (fun j => c * f j) = c * altBinomSum r f := by
  unfold altBinomSum
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro j _; grind

/-- Binomial expansion `(x + 1)^d = ∑_{i=0}^d C(d, i) x^i`. -/
theorem add_one_rpow_eq_binom_sum (x : Rat) (d : Nat) :
    rpow (x + 1) d = sumTo d (fun i => (binom d i : Rat) * rpow x i) := by
  have h := one_sub_rpow_eq_binom_sum (-x) d
  have h1 : 1 - (-x) = x + 1 := by grind
  rw [h1] at h
  rw [h]
  apply sumTo_congr
  intro i _
  have hneg : signRat i * rpow (-x) i = rpow x i := by
    clear h h1
    induction i with
    | zero => simp [signRat, rpow]
    | succ k ih =>
      rw [signRat_succ, rpow_succ, rpow_succ]
      grind
  calc
    signRat i * (binom d i : Rat) * rpow (-x) i
      = (binom d i : Rat) * (signRat i * rpow (-x) i) := by grind
    _ = (binom d i : Rat) * rpow x i := by rw [hneg]

/-- **Vol 2B Theorem B1 (Finite Difference Annihilation of Low-Degree Polynomials)**:
    For every `d < r`, `∑_{j=0}^r (-1)^j C(r, j) j^d = 0`.
    This is the exact mechanism proving that the long and short models in Theorem B1
    match on all `k`-wise marginals (`k = r - 1`). -/
theorem altBinomSum_pow_zero : ∀ (d r : Nat), d < r →
    altBinomSum r (fun j => rpow (j : Rat) d) = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r hdr
    cases r with
    | zero => omega
    | succ r' =>
      rw [altBinomSum_succ]
      cases d with
      | zero =>
        simp only [rpow]
        grind
      | succ d' =>
        -- Expand (j + 1)^(d' + 1) = j^(d' + 1) + ∑_{i=0}^{d'} C(d'+1, i) j^i
        have hstep : altBinomSum r' (fun j => rpow ((j + 1 : Nat) : Rat) (d' + 1))
            = altBinomSum r' (fun j => rpow (j : Rat) (d' + 1))
              + sumTo d' (fun i => (binom (d' + 1) i : Rat) * altBinomSum r' (fun j => rpow (j : Rat) i)) := by
          have hexp : ∀ j : Nat,
              rpow ((j + 1 : Nat) : Rat) (d' + 1)
              = rpow (j : Rat) (d' + 1)
                + sumTo d' (fun i => (binom (d' + 1) i : Rat) * rpow (j : Rat) i) := by
            intro j
            have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := Rat.natCast_add j 1
            rw [hcast, add_one_rpow_eq_binom_sum]
            simp only [sumTo, binom_self]
            grind
          have hcongr : altBinomSum r' (fun j => rpow ((j + 1 : Nat) : Rat) (d' + 1))
              = altBinomSum r' (fun j => rpow (j : Rat) (d' + 1)
                  + sumTo d' (fun i => (binom (d' + 1) i : Rat) * rpow (j : Rat) i)) := by
            unfold altBinomSum
            apply sumTo_congr; intro j _; dsimp only; rw [hexp j]
          rw [hcongr, altBinomSum_add]
          congr 1
          -- Pull sumTo d' outside altBinomSum r'
          clear hcongr hexp ih hdr
          suffices hpull : ∀ m (g : Nat → Nat → Rat),
              altBinomSum r' (fun j => sumTo m (fun i => g i j))
              = sumTo m (fun i => altBinomSum r' (fun j => g i j)) by
            rw [hpull]
            apply sumTo_congr; intro i _
            exact altBinomSum_mul_left r' _ _
          intro m g
          induction m with
          | zero => rfl
          | succ m' ihm =>
            simp only [sumTo]
            rw [altBinomSum_add, ihm]
        rw [hstep]
        have hzero : sumTo d' (fun i => (binom (d' + 1) i : Rat) * altBinomSum r' (fun j => rpow (j : Rat) i)) = 0 := by
          have hall : ∀ m, m ≤ d' →
              sumTo m (fun i => (binom (d' + 1) i : Rat) * altBinomSum r' (fun j => rpow (j : Rat) i)) = 0 := by
            intro m hm
            induction m with
            | zero =>
              simp only [sumTo]
              rw [ih 0 (by omega) r' (by omega)]; grind
            | succ m' ihm =>
              simp only [sumTo]
              rw [ihm (Nat.le_of_succ_le hm), ih (m' + 1) (by omega) r' (by omega)]
              grind
          exact hall d' (Nat.le_refl d')
        rw [hzero]; grind

/-- **Vol 2B Theorem B1 (Perturbed Layer Weights)**:
    In the short model, `p'_0 = 0` (so the hidden `r`-set `S_0` hits every positive-weight block)
    and `∑_{j=0}^r p'_j = ∑_{j=0}^r p_j` (total mass is preserved). -/
theorem hidden_layer_zero_and_sum (r : Nat) (hr : 1 ≤ r) (p : Nat → Rat) (c0 : Rat)
    (hp0 : p 0 = c0) :
    let p' (j : Nat) : Rat := p j - signRat j * (binom r j : Rat) * c0
    p' 0 = 0 ∧ sumTo r p' = sumTo r p := by
  dsimp only
  constructor
  · simp [signRat, binom, hp0]; grind
  · rw [sumTo_sub]
    have h0 : sumTo r (fun j => signRat j * (binom r j : Rat) * c0) = 0 :=
      altBinomSum_const_zero r hr c0
    rw [h0]; grind

/-- **Vol 2B Corollary B2 Benchmark**: For `m = 100, k = 3, r = 4`, `C(100, 4) = 3,921,225`
    and the deterministic worst-case certificate size is `m / 2 + 1 = 51`. -/
theorem cor_b2_benchmark_100_4 :
    binom 100 4 = 3921225 ∧ 100 / 2 + 1 = 51 := by
  decide

#print axioms binomial_moment_conversion
#print axioms chebyshev_odd_endpoint_factorization
#print axioms shifted_endpoint_polynomial_identity
#print axioms altBinomSum_const_zero
#print axioms altBinomSum_pow_zero
#print axioms hidden_layer_zero_and_sum
#print axioms cor_b2_benchmark_100_4

end ConstrainedZeta.Vol02.LowOrderInfo
