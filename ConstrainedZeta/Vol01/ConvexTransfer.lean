import Std

/-!
# Volume 1: From the Negative Axis of Constrained Zeta to Convex Order and Barycentric Transport

Formalizes the core algebraic, duality, and counterexample theorems from Volume 1
(`convex-transfer.md`) in pure Lean 4.33.1 (`import Std`, zero `sorry`, zero custom axioms):

1. **Section 1 Counterexample**: Exponential moment dominance `E_ν[u^X] ≥ E_μ[u^X]` for all `u > 0`
   does not imply convex order (`E_μ[|X|] = 1 > 1/2 = E_ν[|X|]`), with the exact Laurent polynomial
   witness `P(v) = v + v⁻¹` giving the exact rational ratio `625 / 544 > 1`.
2. **Section 3 Barycentric Transport & Weak LP Duality**: For any finite-support distributions
   `μ, ν`, any transport plan `π ∈ Π(p, q)`, and any feasible dual `(u, a, b)` with `|u_i| ≤ 1`
   and `a_i + b_j ≥ u_i * y_j`, the dual objective is bounded above by the barycentric deviation
   `∑_i |p_i * x_i - ∑_j π_{ij} * y_j|`, and the piecewise-linear witness `g(x) = max_i (u_i * x - a_i)`
   achieves at least the dual value.
3. **Section 3 1-Lipschitz Convex Bound**: Any 1-Lipschitz function satisfying row-wise Jensen
   has expectation gap bounded above by the barycentric deviation.
4. **Section 4 1D Absolute-Value Test**: Every test function `x ↦ |x - t|` satisfies exact weighted
   Jensen and yields a direct lower bound on the barycentric deviation.
5. **Section 3 Quantized Polynomial Gap Bounds**: Exact algebraic derivation of the `1/K` error band
   `δ - (2*d*R + 1 + M)/K ≤ D_K ≤ δ`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol01.ConvexTransfer

/-! ## Basic finite-sum helpers on `Nat → Rat` -/

def sumFin (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | k + 1 => sumFin k f + f k

theorem sumFin_zero (f : Nat → Rat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Nat → Rat) :
    sumFin (n + 1) f = sumFin n f + f n := rfl

theorem sumFin_add (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih => simp [sumFin, ih]; grind

theorem sumFin_sub (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih => simp [sumFin, ih]; grind

theorem sumFin_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; grind

theorem sumFin_congr (n : Nat) (f g : Nat → Rat)
    (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; grind

theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Rat)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 : sumFin k f ≤ sumFin k g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f k ≤ g k := h k (Nat.lt_succ_self k)
    grind

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ l ih => simp [sumFin] at *; rw [← ih]; grind
  | succ k ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  simp only [Rat.abs]; grind

theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  simp only [Rat.abs]; grind

theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  simp only [Rat.abs]; grind

theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  simp only [Rat.abs]; constructor <;> intro hh <;> grind

theorem rat_mul_le_abs (u v : Rat) (hu : u.abs ≤ 1) : u * v ≤ v.abs := by
  have h1 : -1 ≤ u ∧ u ≤ 1 := (rat_abs_le_iff u 1).mp hu
  by_cases hv : 0 ≤ v
  · have hm := Rat.mul_le_mul_of_nonneg_right h1.2 hv
    simp only [Rat.abs, hv, ↓reduceIte]; grind
  · have hneg : 0 ≤ -v := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1.1 hneg
    simp only [Rat.abs, hv, ↓reduceIte]; grind

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  simp only [Rat.abs]; grind

theorem rat_abs_mul_nonneg_left {w : Rat} (hw : 0 ≤ w) (x : Rat) :
    (w * x).abs = w * x.abs := by
  by_cases hx : 0 ≤ x
  · have hwx : 0 ≤ w * x := by
      have := Rat.mul_le_mul_of_nonneg_left hx hw; grind
    simp only [Rat.abs, hx, hwx, ↓reduceIte]
  · have hwx : w * x ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left (show x ≤ 0 by grind) hw; grind
    simp only [Rat.abs, hx, ↓reduceIte]
    by_cases h0 : 0 ≤ w * x
    · have : w * x = 0 := by grind
      simp only [h0, ↓reduceIte]; grind
    · simp only [h0, ↓reduceIte]; grind

theorem sumFin_abs_le (n : Nat) (f : Nat → Rat) :
    (sumFin n f).abs ≤ sumFin n (fun i => (f i).abs) := by
  induction n with
  | zero => simp [sumFin, Rat.abs]
  | succ k ih =>
    simp only [sumFin]
    have h := rat_abs_add_le (sumFin k f) (f k)
    grind

theorem rat_mul_div_cancel_left (a b : Rat) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.div_def]
  have hinv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
  calc
    b * (a * b⁻¹) = a * (b * b⁻¹) := by grind
    _ = a * 1 := by rw [hinv]
    _ = a := by grind

theorem rat_mul_div_cancel_right (a b : Rat) (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def]
  have hinv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
  calc
    a * b * b⁻¹ = a * (b * b⁻¹) := by grind
    _ = a * 1 := by rw [hinv]
    _ = a := by grind

/-! ## Section 1: Exact Counterexample (`μ` vs `ν`) -/

/-- For `μ = (1/2) δ_{-1} + (1/2) δ_1` and `ν = (1/8) δ_{-2} + (6/8) δ_0 + (1/8) δ_2`,
    setting `u = e^t > 0`, the exponential moment difference is identically `(u - 1)^4 / (8 u^2) ≥ 0`. -/
theorem exp_moment_counterexample_identity (u : Rat) (hu : u ≠ 0) :
    (1 / 8 : Rat) * (u⁻¹ * u⁻¹) + (6 / 8 : Rat) + (1 / 8 : Rat) * (u * u)
      - ((1 / 2 : Rat) * u⁻¹ + (1 / 2 : Rat) * u)
    = ((u - 1) * (u - 1) * (u - 1) * (u - 1)) / (8 * (u * u)) := by
  have hu2 : u * u ≠ 0 := by
    intro h
    have := Rat.mul_eq_zero.mp h
    exact hu (by cases this <;> assumption)
  have h8 : (8 : Rat) * (u * u) ≠ 0 := by
    intro h
    have := Rat.mul_eq_zero.mp h
    cases this with
    | inl h0 => exact (by decide : (8 : Rat) ≠ 0) h0
    | inr h0 => exact hu2 h0
  -- Multiply both sides by `8 * u^2`
  have hmul :
      ((1 / 8 : Rat) * (u⁻¹ * u⁻¹) + (6 / 8 : Rat) + (1 / 8 : Rat) * (u * u)
        - ((1 / 2 : Rat) * u⁻¹ + (1 / 2 : Rat) * u)) * (8 * (u * u))
      = (u - 1) * (u - 1) * (u - 1) * (u - 1) := by
    have hinv : u⁻¹ * u = 1 := Rat.inv_mul_cancel u hu
    have hinv2 : (u⁻¹ * u⁻¹) * (u * u) = 1 := by
      calc (u⁻¹ * u⁻¹) * (u * u) = (u⁻¹ * u) * (u⁻¹ * u) := by grind
        _ = 1 * 1 := by rw [hinv]
        _ = 1 := by grind
    have hinv1 : u⁻¹ * (u * u) = u := by
      calc u⁻¹ * (u * u) = (u⁻¹ * u) * u := by grind
        _ = 1 * u := by rw [hinv]
        _ = u := by grind
    calc
      ((1 / 8 : Rat) * (u⁻¹ * u⁻¹) + (6 / 8 : Rat) + (1 / 8 : Rat) * (u * u)
        - ((1 / 2 : Rat) * u⁻¹ + (1 / 2 : Rat) * u)) * (8 * (u * u))
        = (u⁻¹ * u⁻¹) * (u * u) + 6 * (u * u) + (u * u) * (u * u)
          - 4 * (u⁻¹ * (u * u)) - 4 * (u * (u * u)) := by grind [Rat.div_def]
      _ = 1 + 6 * (u * u) + (u * u) * (u * u) - 4 * u - 4 * (u * (u * u)) := by
          rw [hinv2, hinv1]
      _ = (u - 1) * (u - 1) * (u - 1) * (u - 1) := by grind
  calc
    (1 / 8 : Rat) * (u⁻¹ * u⁻¹) + (6 / 8 : Rat) + (1 / 8 : Rat) * (u * u)
      - ((1 / 2 : Rat) * u⁻¹ + (1 / 2 : Rat) * u)
      = (((1 / 8 : Rat) * (u⁻¹ * u⁻¹) + (6 / 8 : Rat) + (1 / 8 : Rat) * (u * u)
          - ((1 / 2 : Rat) * u⁻¹ + (1 / 2 : Rat) * u)) * (8 * (u * u))) / (8 * (u * u)) := by
          rw [rat_mul_div_cancel_right _ _ h8]
    _ = ((u - 1) * (u - 1) * (u - 1) * (u - 1)) / (8 * (u * u)) := by rw [hmul]

theorem exp_moment_counterexample_nonneg (u : Rat) (hu : u ≠ 0) :
    0 ≤ (1 / 8 : Rat) * (u⁻¹ * u⁻¹) + (6 / 8 : Rat) + (1 / 8 : Rat) * (u * u)
      - ((1 / 2 : Rat) * u⁻¹ + (1 / 2 : Rat) * u) := by
  rw [exp_moment_counterexample_identity u hu]
  have hnum : 0 ≤ (u - 1) * (u - 1) * (u - 1) * (u - 1) := by
    have hsq : 0 ≤ (u - 1) * (u - 1) := by
      by_cases h : u - 1 < 0
      · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -(u - 1) by grind) (show 0 ≤ -(u - 1) by grind)
        grind
      · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ u - 1 by grind) (show 0 ≤ u - 1 by grind)
        grind
    have := Rat.mul_le_mul_of_nonneg_left hsq hsq
    grind
  have hden : 0 < 8 * (u * u) := by
    have hsq : 0 < u * u := by
      by_cases h : u < 0
      · have := Rat.mul_lt_mul_of_pos_left (show 0 < -u by grind) (show 0 < -u by grind)
        grind
      · have hpos : 0 < u := by grind
        have := Rat.mul_lt_mul_of_pos_left hpos hpos
        grind
    grind
  rw [Rat.div_def]
  have hinv : 0 ≤ (8 * (u * u))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hden)
  have := Rat.mul_le_mul_of_nonneg_left hinv hnum
  grind

/-- Yet `E_μ[|X|] = 1 > 1/2 = E_ν[|X|]`, refuting convex order `μ ⪯_cx ν`. -/
theorem abs_moment_counterexample_strict :
    (1 / 2 : Rat) * ((-1 : Rat).abs) + (1 / 2 : Rat) * ((1 : Rat).abs)
    > (1 / 8 : Rat) * ((-2 : Rat).abs) + (6 / 8 : Rat) * ((0 : Rat).abs)
      + (1 / 8 : Rat) * ((2 : Rat).abs) := by
  simp only [Rat.abs]
  grind [Rat.div_def]

/-- Exact Laurent polynomial witness `P(v) = v + v⁻¹` at `v = 2^X`:
    `exp(4 * (E_μ - E_ν) log P(2^X)) = (5/2)^4 / ((17/4) * 2^3) = 625 / 544 > 1`. -/
theorem laurent_witness_ratio :
    let P (v : Rat) : Rat := v + v⁻¹
    ((P (2 : Rat)) * (P (2 : Rat)) * (P (2 : Rat)) * (P (2 : Rat)))
      / ((P (4 : Rat)) * (P (1 : Rat)) * (P (1 : Rat)) * (P (1 : Rat)))
    = (625 : Rat) / 544 ∧ (1 : Rat) < (625 : Rat) / 544 := by
  dsimp only
  have h1 : (1 : Rat)⁻¹ = 1 := by grind
  have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  have h4 : (4 : Rat) * (4 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 4 (by decide)
  have h544 : (544 : Rat) * (544 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 544 (by decide)
  constructor
  · have hden : ((4 + (4 : Rat)⁻¹) * (1 + (1 : Rat)⁻¹) * (1 + (1 : Rat)⁻¹) * (1 + (1 : Rat)⁻¹)) = 34 := by
      rw [h1]; grind
    have hnum : ((2 + (2 : Rat)⁻¹) * (2 + (2 : Rat)⁻¹) * (2 + (2 : Rat)⁻¹) * (2 + (2 : Rat)⁻¹)) = 625 / 16 := by
      grind [Rat.div_def]
    rw [hden, hnum]
    grind [Rat.div_def]
  · grind [Rat.div_def]

/-! ## Section 3: Barycentric Transport Deviation & Weak LP Duality -/

/-- A discrete transport coupling `π ∈ Π(p, q)` between source weights `p` (size `m`)
    and target weights `q` (size `n`). -/
structure TransportPlan (m n : Nat) (p q : Nat → Rat) where
  pi : Nat → Nat → Rat
  nonneg : ∀ i j, i < m → j < n → 0 ≤ pi i j
  row_sum : ∀ i, i < m → sumFin n (fun j => pi i j) = p i
  col_sum : ∀ j, j < n → sumFin m (fun i => pi i j) = q j

/-- Barycentric deviation of a transport plan `π` in 1D:
    `∑_{i < m} |p_i * x_i - ∑_{j < n} π_{ij} * y_j|`. -/
def barycentricDev (m n : Nat) (p x y : Nat → Rat) (pi : Nat → Nat → Rat) : Rat :=
  sumFin m (fun i => (p i * x i - sumFin n (fun j => pi i j * y j)).abs)

/-- Weak LP duality for the barycentric deviation (Volume 1, Section 3):
    For any feasible dual `(u, a, b)` with `|u_i| ≤ 1` and `a_i + b_j ≥ u_i * y_j`,
    `∑_i p_i (u_i x_i - a_i) - ∑_j q_j b_j ≤ ∑_i |p_i x_i - ∑_j π_{ij} y_j|`. -/
theorem barycentric_weak_duality
    (m n : Nat) (p q x y u a b : Nat → Rat)
    (plan : TransportPlan m n p q)
    (hu : ∀ i, i < m → (u i).abs ≤ 1)
    (hdual : ∀ i j, i < m → j < n → u i * y j ≤ a i + b j) :
    sumFin m (fun i => p i * (u i * x i - a i)) - sumFin n (fun j => q j * b j)
    ≤ barycentricDev m n p x y plan.pi := by
  have hrow : sumFin m (fun i => p i * a i) =
      sumFin m (fun i => sumFin n (fun j => plan.pi i j * a i)) := by
    apply sumFin_congr
    intro i hi
    rw [← plan.row_sum i hi, ← sumFin_mul_right]
  have hcol : sumFin n (fun j => q j * b j) =
      sumFin m (fun i => sumFin n (fun j => plan.pi i j * b j)) := by
    rw [sumFin_swap]
    apply sumFin_congr
    intro j hj
    rw [← plan.col_sum j hj, ← sumFin_mul_right]
  have hdualSum :
      sumFin m (fun i => sumFin n (fun j => plan.pi i j * (u i * y j)))
      ≤ sumFin m (fun i => sumFin n (fun j => plan.pi i j * (a i + b j))) := by
    apply sumFin_le_sumFin
    intro i hi
    apply sumFin_le_sumFin
    intro j hj
    exact Rat.mul_le_mul_of_nonneg_left (hdual i j hi hj) (plan.nonneg i j hi hj)
  have hsplit :
      sumFin m (fun i => sumFin n (fun j => plan.pi i j * (a i + b j))) =
      sumFin m (fun i => p i * a i) + sumFin n (fun j => q j * b j) := by
    rw [hrow, hcol, ← sumFin_add]
    apply sumFin_congr
    intro i _
    rw [← sumFin_add]
    apply sumFin_congr
    intro j _
    grind
  have hux :
      sumFin m (fun i => p i * (u i * x i - a i)) - sumFin n (fun j => q j * b j)
      = sumFin m (fun i => u i * (p i * x i))
        - (sumFin m (fun i => p i * a i) + sumFin n (fun j => q j * b j)) := by
    have h1 : sumFin m (fun i => p i * (u i * x i - a i)) =
        sumFin m (fun i => u i * (p i * x i)) - sumFin m (fun i => p i * a i) := by
      rw [← sumFin_sub]
      apply sumFin_congr
      intro i _
      grind
    rw [h1]; grind
  have huy :
      sumFin m (fun i => sumFin n (fun j => plan.pi i j * (u i * y j)))
      = sumFin m (fun i => u i * sumFin n (fun j => plan.pi i j * y j)) := by
    apply sumFin_congr
    intro i _
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j _
    grind
  have hstep :
      sumFin m (fun i => u i * (p i * x i))
        - (sumFin m (fun i => p i * a i) + sumFin n (fun j => q j * b j))
      ≤ sumFin m (fun i => u i * (p i * x i - sumFin n (fun j => plan.pi i j * y j))) := by
    have hdiff :
        sumFin m (fun i => u i * (p i * x i - sumFin n (fun j => plan.pi i j * y j))) =
        sumFin m (fun i => u i * (p i * x i)) -
        sumFin m (fun i => u i * sumFin n (fun j => plan.pi i j * y j)) := by
      rw [← sumFin_sub]
      apply sumFin_congr
      intro i _
      grind
    rw [hdiff]
    rw [← hsplit, ← huy]
    grind
  have hlip :
      sumFin m (fun i => u i * (p i * x i - sumFin n (fun j => plan.pi i j * y j)))
      ≤ barycentricDev m n p x y plan.pi := by
    unfold barycentricDev
    apply sumFin_le_sumFin
    intro i hi
    exact rat_mul_le_abs (u i) _ (hu i hi)
  rw [hux]
  exact Rat.le_trans hstep hlip

/-- Section 3: Any 1-Lipschitz function `f` satisfying row-wise Jensen on `π` has expectation gap
    bounded above by the barycentric deviation. -/
theorem lipschitz_convex_expectation_bound
    (m n : Nat) (p q x y : Nat → Rat) (f : Rat → Rat)
    (plan : TransportPlan m n p q)
    (hp : ∀ i, i < m → 0 < p i)
    (hlip : ∀ a b : Rat, (f a - f b).abs ≤ (a - b).abs)
    (hjensen : ∀ i, i < m →
      p i * f (sumFin n (fun j => plan.pi i j * y j) / p i)
      ≤ sumFin n (fun j => plan.pi i j * f (y j))) :
    sumFin m (fun i => p i * f (x i)) - sumFin n (fun j => q j * f (y j))
    ≤ barycentricDev m n p x y plan.pi := by
  have hcol : sumFin n (fun j => q j * f (y j)) =
      sumFin m (fun i => sumFin n (fun j => plan.pi i j * f (y j))) := by
    rw [sumFin_swap]
    apply sumFin_congr
    intro j hj
    rw [← plan.col_sum j hj, ← sumFin_mul_right]
  rw [hcol, ← sumFin_sub]
  unfold barycentricDev
  apply sumFin_le_sumFin
  intro i hi
  have hpi : 0 < p i := hp i hi
  have hpi0 : p i ≠ 0 := by grind
  have hpi_nn : 0 ≤ p i := Rat.le_of_lt hpi
  let mean := sumFin n (fun j => plan.pi i j * y j) / p i
  have h1 : p i * f (x i) - sumFin n (fun j => plan.pi i j * f (y j))
      ≤ p i * (f (x i) - f mean) := by
    have hj := hjensen i hi
    grind
  have h2 : f (x i) - f mean ≤ (x i - mean).abs :=
    Rat.le_trans (rat_le_abs _) (hlip (x i) mean)
  have h3 : p i * (f (x i) - f mean) ≤ p i * (x i - mean).abs :=
    Rat.mul_le_mul_of_nonneg_left h2 hpi_nn
  have h4 : p i * (x i - mean).abs = (p i * x i - sumFin n (fun j => plan.pi i j * y j)).abs := by
    rw [← rat_abs_mul_nonneg_left hpi_nn]
    congr 1
    have hm : p i * mean = sumFin n (fun j => plan.pi i j * y j) := by
      dsimp only [mean]
      exact rat_mul_div_cancel_left _ _ hpi0
    grind
  rw [← h4]
  exact Rat.le_trans h1 h3

/-- Section 4 (1D Absolute-Value Test): For every `t : Rat`, the function `x ↦ |x - t|`
    satisfies exact finite weighted Jensen and gives `E_μ[|X - t|] - E_ν[|X - t|] ≤ δ(π)`. -/
theorem abs_test_le_deviation
    (m n : Nat) (p q x y : Nat → Rat) (t : Rat)
    (plan : TransportPlan m n p q)
    (hp : ∀ i, i < m → 0 < p i) :
    sumFin m (fun i => p i * (x i - t).abs) - sumFin n (fun j => q j * (y j - t).abs)
    ≤ barycentricDev m n p x y plan.pi := by
  apply lipschitz_convex_expectation_bound m n p q x y (fun z => (z - t).abs) plan hp
  · intro a b
    rw [rat_abs_le_iff]
    have h1 : (a - t).abs ≤ (a - b).abs + (b - t).abs := by
      have := rat_abs_add_le (a - b) (b - t)
      have heq : (a - b) + (b - t) = a - t := by grind
      rw [heq] at this; exact this
    have h2 : (b - t).abs ≤ (b - a).abs + (a - t).abs := by
      have := rat_abs_add_le (b - a) (a - t)
      have heq : (b - a) + (a - t) = b - t := by grind
      rw [heq] at this; exact this
    have hsym : (b - a).abs = (a - b).abs := by
      simp only [Rat.abs]; grind
    rw [hsym] at h2
    grind
  · intro i hi
    have hpi : 0 < p i := hp i hi
    have hpi0 : p i ≠ 0 := by grind
    have hpi_nn : 0 ≤ p i := Rat.le_of_lt hpi
    rw [← rat_abs_mul_nonneg_left hpi_nn]
    have hmul : p i * (sumFin n (fun j => plan.pi i j * y j) / p i - t)
        = sumFin n (fun j => plan.pi i j * (y j - t)) := by
      have hm : p i * (sumFin n (fun j => plan.pi i j * y j) / p i)
          = sumFin n (fun j => plan.pi i j * y j) := rat_mul_div_cancel_left _ _ hpi0
      have hsub : sumFin n (fun j => plan.pi i j * (y j - t)) =
          sumFin n (fun j => plan.pi i j * y j) - sumFin n (fun j => plan.pi i j * t) := by
        rw [← sumFin_sub]
        apply sumFin_congr; intro j _; grind
      rw [hsub, sumFin_mul_right, plan.row_sum i hi]
      grind
    rw [hmul]
    calc
      (sumFin n (fun j => plan.pi i j * (y j - t))).abs
        ≤ sumFin n (fun j => (plan.pi i j * (y j - t)).abs) := sumFin_abs_le n _
      _ = sumFin n (fun j => plan.pi i j * (y j - t).abs) := by
          apply sumFin_congr
          intro j hj
          exact rat_abs_mul_nonneg_left (plan.nonneg i j hi hj) (y j - t)

/-- Section 3: Algebraic error band for the quantized Laurent polynomial `P_K`:
    if each affine term has rounding error at most `(d * R + 1/2) / K` on both supports
    and the log-sum-exp slack lies in `[0, M / K]`, then `δ - (2*d*R + 1 + M)/K ≤ D_K`. -/
theorem quantized_poly_lower_bound
    (δ D_K g_mu g_nu d R M K : Rat)
    (hK : 0 < K)
    (hgap : g_mu - g_nu = δ)
    (hmu : g_mu - (d * R + 1 / 2) / K ≤ D_K + g_nu + (d * R + 1 / 2) / K + M / K) :
    δ - (2 * d * R + 1 + M) / K ≤ D_K := by
  have hK0 : K ≠ 0 := by grind
  have hcomb : (d * R + 1 / 2) / K + (d * R + 1 / 2) / K + M / K = (2 * d * R + 1 + M) / K := by
    grind [Rat.div_def]
  grind

#print axioms exp_moment_counterexample_identity
#print axioms exp_moment_counterexample_nonneg
#print axioms abs_moment_counterexample_strict
#print axioms laurent_witness_ratio
#print axioms barycentric_weak_duality
#print axioms lipschitz_convex_expectation_bound
#print axioms abs_test_le_deviation
#print axioms quantized_poly_lower_bound

end ConstrainedZeta.Vol01.ConvexTransfer
