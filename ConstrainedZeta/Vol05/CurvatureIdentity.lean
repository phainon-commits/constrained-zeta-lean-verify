import Std

/-!
# Volume 5: Curvature Identity at Record Points of Orthogonal Polynomials on the Unit Circle

Formalizes **Theorem J1** (Equations (2), (3), and (8)) from Volume 5
(`J-纪录点的曲率恒等式.md`) in pure Lean 4.33.1 (`import Std`, zero `sorry`, zero custom axioms):

1. **Complex algebraic step (`re_w_one_sub_w_identity`, `step_curvature_from_w`)**:
   Derives Equation (8):
   `(u_j' + u_j^2) - (u_{j-1}' + u_{j-1}^2) = 2 m_j (u_j - u_{j-1}) - (K_j^2 / 4) * (1/A_{j-1}^2 - 1/A_j^2)`.
2. **Weighted mean square identity (`delta_m_square_identity`)**:
   From `K_{i+1} * m_{i+1} - K_i * m_i = A_i * u_i` and `K_{i+1} = K_i + A_i`, proves
   `2 u_i (m_{i+1} - m_i) = m_{i+1}^2 - m_i^2 + (2 K_{i+1} / A_i - 1) * (m_{i+1} - m_i)^2`.
3. **Theorem J1 Equation (2) (`theorem_j1_curvature_identity`)**:
   Telescoping Equation (8) from `j = 1` to `N` with `u_0 = u_0' = m_1 = 0` gives for every `N ≥ 1`:
   `-u_N' = V_N + (1/4) * ∑_{i=0}^{N-1} (K_{i+1}^2 - K_i^2) * (1/A_i^2 - 1/A_N^2)`.
4. **Theorem J1 Equation (3) (`theorem_j1_record_lower_bound`)**:
   Proves `V_N ≥ 0` unconditionally, and at any record point (`A_N ≥ A_i > 0` for all `i < N`):
   `-u_N' ≥ (1/4) * ∑_{i=0}^{N-1} (1 - A_i^2 / A_N^2) ≥ 0`.
-/

set_option autoImplicit false

namespace ConstrainedZeta.Vol05.CurvatureIdentity

def sumFin (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | k + 1 => sumFin k f + f k

theorem sumFin_zero (f : Nat → Rat) : sumFin 0 f = 0 := rfl
theorem sumFin_succ (n : Nat) (f : Nat → Rat) : sumFin (n + 1) f = sumFin n f + f n := rfl

theorem sumFin_add (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih => simp [sumFin, ih]; grind

theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Rat)
    (h : ∀ i, i < n → f i ≤ g i) : sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    grind

theorem sumFin_nonneg (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  have h0 : sumFin n (fun _ => 0) = 0 := by
    clear h
    induction n with
    | zero => rfl
    | succ k ih => rw [sumFin_succ, ih]; grind
  rw [← h0]
  exact sumFin_le_sumFin n _ _ h

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_le_mul_of_nonneg_left h h; grind
  · have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

theorem rat_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def]
  have hc : b⁻¹ * b = 1 := Rat.inv_mul_cancel b hb
  calc
    a * b⁻¹ * b = a * (b⁻¹ * b) := by grind
    _ = a * 1 := by rw [hc]
    _ = a := by grind

/-! ## Section 3: Complex Step Identity & Equation (8) -/

/-- Exact identity `Re(W(1 - W)) = (1 - (1 - 2 Re W)^2)/4 + (Im W)^2`. -/
theorem re_w_one_sub_w_identity (wr wi : Rat) :
    wr * (1 - wr) + wi * wi = (1 - (1 - 2 * wr) * (1 - 2 * wr)) / 4 + wi * wi := by
  grind [Rat.div_def]

/-- **Vol 5J Equation (8)**:
    From `1 - 2 wr = A_{j-1} / A_j`, `θ' = K_j / A_{j-1}`, `u_j - u_{j-1} = -θ' wi`, and
    `u_j' - u_{j-1}' = (2 m_j - 2 u_{j-1})(u_j - u_{j-1}) - (θ')^2 (wr(1 - wr) + wi^2)`,
    deduce Equation (8). -/
theorem step_curvature_from_w
    (A_prev A_curr K_curr u_prev u_curr u_prev' u_curr' m_curr theta' wr wi : Rat)
    (hA_prev : A_prev ≠ 0) (hA_curr : A_curr ≠ 0)
    (hwr : 1 - 2 * wr = A_prev / A_curr)
    (hth : theta' = K_curr / A_prev)
    (hv : u_curr - u_prev = -theta' * wi)
    (hv' : u_curr' - u_prev' = (2 * m_curr - 2 * u_prev) * (u_curr - u_prev)
            - (theta' * theta') * (wr * (1 - wr) + wi * wi)) :
    (u_curr' + u_curr * u_curr) - (u_prev' + u_prev * u_prev)
    = 2 * m_curr * (u_curr - u_prev)
      - ((K_curr * K_curr) / 4) * (1 / (A_prev * A_prev) - 1 / (A_curr * A_curr)) := by
  rw [re_w_one_sub_w_identity, hwr] at hv'
  have hvsq : (theta' * theta') * (wi * wi) = (u_curr - u_prev) * (u_curr - u_prev) := by
    rw [hv]; grind
  have hinv_p : A_prev * A_prev⁻¹ = 1 := Rat.mul_inv_cancel A_prev hA_prev
  have hinv_c : A_curr * A_curr⁻¹ = 1 := Rat.mul_inv_cancel A_curr hA_curr
  have hthsq : (theta' * theta') * ((1 - (A_prev / A_curr) * (A_prev / A_curr)) / 4)
      = ((K_curr * K_curr) / 4) * (1 / (A_prev * A_prev) - 1 / (A_curr * A_curr)) := by
    rw [hth]
    have hmul_inv : ∀ x y : Rat, x ≠ 0 → y ≠ 0 → (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
      intro x y hx hy
      have hxy : x * y ≠ 0 := by
        intro h; cases Rat.mul_eq_zero.mp h with
        | inl h0 => exact hx h0
        | inr h0 => exact hy h0
      have h1 : (x * y) * (x⁻¹ * y⁻¹) = 1 := by
        have hxi := Rat.mul_inv_cancel x hx
        have hyi := Rat.mul_inv_cancel y hy
        calc (x * y) * (x⁻¹ * y⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by grind
          _ = 1 * 1 := by rw [hxi, hyi]
          _ = 1 := by grind
      have h2 := Rat.inv_mul_cancel (x * y) hxy
      calc (x * y)⁻¹ = (x * y)⁻¹ * 1 := by grind
        _ = (x * y)⁻¹ * ((x * y) * (x⁻¹ * y⁻¹)) := by rw [← h1]
        _ = ((x * y)⁻¹ * (x * y)) * (x⁻¹ * y⁻¹) := by grind
        _ = 1 * (x⁻¹ * y⁻¹) := by rw [h2]
        _ = x⁻¹ * y⁻¹ := by grind
    have hp2 := hmul_inv A_prev A_prev hA_prev hA_prev
    have hc2 := hmul_inv A_curr A_curr hA_curr hA_curr
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, hp2, hc2]
    grind
  grind

/-- **Vol 5J §3 (Weighted Mean Square Identity)**:
    If `K_{i+1} = K_i + A_i` and `K_{i+1} * m_{i+1} - K_i * m_i = A_i * u_i` with `A_i ≠ 0`,
    then `2 u_i (m_{i+1} - m_i) = m_{i+1}^2 - m_i^2 + (2 K_{i+1} / A_i - 1) * (m_{i+1} - m_i)^2`. -/
theorem delta_m_square_identity (A_i K_i K_next u_i m_i m_next : Rat)
    (hA : A_i ≠ 0)
    (hK : K_next = K_i + A_i)
    (hm : K_next * m_next - K_i * m_i = A_i * u_i) :
    2 * u_i * (m_next - m_i)
    = (m_next * m_next - m_i * m_i)
      + (2 * K_next / A_i - 1) * ((m_next - m_i) * (m_next - m_i)) := by
  have hrel : A_i * (u_i - m_i) = K_next * (m_next - m_i) := by grind
  have hdiv : (2 * K_next / A_i) * (m_next - m_i) = 2 * (u_i - m_i) := by
    have hinv : A_i⁻¹ * A_i = 1 := Rat.inv_mul_cancel A_i hA
    rw [Rat.div_def]
    calc
      2 * K_next * A_i⁻¹ * (m_next - m_i)
        = 2 * A_i⁻¹ * (K_next * (m_next - m_i)) := by grind
      _ = 2 * A_i⁻¹ * (A_i * (u_i - m_i)) := by rw [← hrel]
      _ = 2 * (A_i⁻¹ * A_i) * (u_i - m_i) := by grind
      _ = 2 * 1 * (u_i - m_i) := by rw [hinv]
      _ = 2 * (u_i - m_i) := by grind
  grind

/-! ## Theorem J1: Full Curvature Identity (2) and Record-Point Lower Bound (3) -/

/-- Recursive partial sums `K_j = ∑_{i < j} A_i`. -/
def Ksum (A : Nat → Rat) : Nat → Rat
  | 0 => 0
  | j + 1 => Ksum A j + A j

/-- Nonnegative quadratic form `V_N` from Theorem J1 (Equation (2)). -/
def Vform (A u m : Nat → Rat) (N : Nat) : Rat :=
  (u N - m N) * (u N - m N)
  + sumFin (N - 1) (fun k =>
      let i := k + 1
      (2 * Ksum A (i + 1) / A i - 1) * ((m (i + 1) - m i) * (m (i + 1) - m i)))

/-- **Vol 5J Theorem J1 (Equation (2))**:
    Telescoping Equation (8) from `j = 1` to `N` (`N ≥ 1`) with `u_0 = u_0' = m_1 = 0` yields:
    `-u_N' = V_N + (1/4) * ∑_{i=0}^{N-1} (K_{i+1}^2 - K_i^2) * (1/A_i^2 - 1/A_N^2)`. -/
theorem theorem_j1_curvature_identity
    (A u u' m : Nat → Rat) (N : Nat) (hN : 1 ≤ N)
    (hA : ∀ i, i ≤ N → A i ≠ 0)
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 0) (hm1 : m 1 = 0)
    (hm_rec : ∀ i, 1 ≤ i → i < N →
      Ksum A (i + 1) * m (i + 1) - Ksum A i * m i = A i * u i)
    (hstep : ∀ j, 1 ≤ j → j ≤ N →
      (u' j + u j * u j) - (u' (j - 1) + u (j - 1) * u (j - 1))
      = 2 * m j * (u j - u (j - 1))
        - ((Ksum A j * Ksum A j) / 4)
          * (1 / (A (j - 1) * A (j - 1)) - 1 / (A j * A j))) :
    -u' N = Vform A u m N
      + (1 / 4 : Rat) * sumFin N (fun i =>
          (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
          * (1 / (A i * A i) - 1 / (A N * A N))) := by
  -- Prove by induction on M = N - 1 (so N = M + 1)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction M with
  | zero =>
    have hs1 := hstep 1 (Nat.le_refl 1) (Nat.le_refl 1)
    simp only [Vform, sumFin, Ksum, Nat.sub_self, hu0, hu'0, hm1] at hs1 ⊢
    grind [Rat.div_def]
  | succ M ih =>
    have hprev := ih
      (fun i hi => hA i (Nat.le_succ_of_le hi))
      (fun i hi1 hi2 => hm_rec i hi1 (Nat.lt_succ_of_lt hi2))
      (fun j hj1 hj2 => hstep j hj1 (Nat.le_succ_of_le hj2))
    have hs := hstep (M + 2) (by omega) (Nat.le_refl (M + 2))
    have hdm := delta_m_square_identity
      (A (M + 1)) (Ksum A (M + 1)) (Ksum A (M + 2)) (u (M + 1)) (m (M + 1)) (m (M + 2))
      (hA (M + 1) (by omega))
      rfl
      (hm_rec (M + 1) (by omega) (by omega))
    -- Relate sumFin (M+2) at A(M+2) to sumFin (M+1) at A(M+1)
    have htele :
        sumFin (M + 2) (fun i =>
          (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
          * (1 / (A i * A i) - 1 / (A (M + 2) * A (M + 2))))
        = sumFin (M + 1) (fun i =>
          (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
          * (1 / (A i * A i) - 1 / (A (M + 1) * A (M + 1))))
          + (Ksum A (M + 2) * Ksum A (M + 2))
            * (1 / (A (M + 1) * A (M + 1)) - 1 / (A (M + 2) * A (M + 2))) := by
      have hKsq : ∀ L, sumFin L (fun i => Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
          = Ksum A L * Ksum A L := by
        intro L
        induction L with
        | zero => simp [sumFin, Ksum]
        | succ L' ihL => simp only [sumFin, ihL]; grind
      rw [sumFin_succ (M + 1)]
      have hsplit :
          sumFin (M + 1) (fun i =>
            (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
            * (1 / (A i * A i) - 1 / (A (M + 2) * A (M + 2))))
          = sumFin (M + 1) (fun i =>
            (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
            * (1 / (A i * A i) - 1 / (A (M + 1) * A (M + 1))))
            + sumFin (M + 1) (fun i =>
            (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
            * (1 / (A (M + 1) * A (M + 1)) - 1 / (A (M + 2) * A (M + 2)))) := by
        rw [← sumFin_add]
        clear ih hprev hs hdm hKsq
        induction (M + 1) with
        | zero => rfl
        | succ k ihk => simp only [sumFin, ihk]; grind
      have hconst :
          sumFin (M + 1) (fun i =>
            (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
            * (1 / (A (M + 1) * A (M + 1)) - 1 / (A (M + 2) * A (M + 2))))
          = (Ksum A (M + 1) * Ksum A (M + 1))
            * (1 / (A (M + 1) * A (M + 1)) - 1 / (A (M + 2) * A (M + 2))) := by
        rw [← hKsq (M + 1)]
        clear ih hprev hs hdm hKsq hsplit
        generalize (1 / (A (M + 1) * A (M + 1)) - 1 / (A (M + 2) * A (M + 2))) = c
        induction (M + 1) with
        | zero => simp [sumFin]
        | succ k ihk => simp only [sumFin, ihk]; grind
      rw [hsplit, hconst]
      grind
    have hVstep :
        Vform A u m (M + 2) - Vform A u m (M + 1)
        = (u (M + 2) - m (M + 2)) * (u (M + 2) - m (M + 2))
          - (u (M + 1) - m (M + 1)) * (u (M + 1) - m (M + 1))
          + (2 * Ksum A (M + 2) / A (M + 1) - 1)
            * ((m (M + 2) - m (M + 1)) * (m (M + 2) - m (M + 1))) := by
      unfold Vform
      have e1 : M + 2 - 1 = M + 1 := by omega
      have e2 : M + 1 - 1 = M := by omega
      rw [e1, e2, sumFin_succ M]
      grind
    rw [htele]
    have hsub : M + 2 - 1 = M + 1 := by omega
    rw [hsub] at hs
    grind [Rat.div_def]

/-- `Ksum A j ≥ 0` whenever `A i ≥ 0` for all `i < j`. -/
theorem Ksum_nonneg (A : Nat → Rat) (j : Nat) (hA : ∀ i, i < j → 0 ≤ A i) :
    0 ≤ Ksum A j := by
  induction j with
  | zero => simp [Ksum]
  | succ k ih =>
    simp only [Ksum]
    have h1 := ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))
    have h2 := hA k (Nat.lt_succ_self k)
    grind

/-- **Vol 5J Theorem J1 (`V_N ≥ 0`)**:
    Whenever `A i > 0` for all `i ≤ N`, `V_N ≥ 0`. -/
theorem vform_nonneg (A u m : Nat → Rat) (N : Nat)
    (hA : ∀ i, i ≤ N → 0 < A i) :
    0 ≤ Vform A u m N := by
  unfold Vform
  have hsq1 : 0 ≤ (u N - m N) * (u N - m N) := rat_sq_nonneg _
  have hsum : 0 ≤ sumFin (N - 1) (fun k =>
      let i := k + 1
      (2 * Ksum A (i + 1) / A i - 1) * ((m (i + 1) - m i) * (m (i + 1) - m i))) := by
    apply sumFin_nonneg
    intro k hk
    dsimp only
    have hi_le : k + 1 ≤ N := by omega
    have hAi_pos : 0 < A (k + 1) := hA (k + 1) hi_le
    have hAi_neq : A (k + 1) ≠ 0 := by grind
    have hKi_nn : 0 ≤ Ksum A (k + 1) :=
      Ksum_nonneg A (k + 1) (fun j hj => Rat.le_of_lt (hA j (by omega)))
    have hKnext : A (k + 1) ≤ Ksum A (k + 2) := by
      change A (k + 1) ≤ Ksum A (k + 1) + A (k + 1)
      grind
    have hratio : 1 ≤ 2 * Ksum A (k + 2) / A (k + 1) := by
      have hinv_nn : 0 ≤ (A (k + 1))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hAi_pos)
      have hc : A (k + 1) * (A (k + 1))⁻¹ = 1 := Rat.mul_inv_cancel _ hAi_neq
      rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_right (show A (k + 1) ≤ 2 * Ksum A (k + 2) by grind) hinv_nn
      rw [hc] at hm
      exact hm
    have hcoeff : 0 ≤ 2 * Ksum A (k + 2) / A (k + 1) - 1 := by grind
    have hsq2 : 0 ≤ (m (k + 2) - m (k + 1)) * (m (k + 2) - m (k + 1)) := rat_sq_nonneg _
    have := Rat.mul_le_mul_of_nonneg_left hsq2 hcoeff
    grind
  grind

/-- **Vol 5J Theorem J1 (Equation (3) — Record-Point Curvature Lower Bound)**:
    At any record point (`0 < A_i ≤ A_N` for all `i < N`),
    `-u_N' ≥ (1/4) * ∑_{i=0}^{N-1} (1 - A_i^2 / A_N^2) ≥ 0`. -/
theorem theorem_j1_record_lower_bound
    (A u u' m : Nat → Rat) (N : Nat) (hN : 1 ≤ N)
    (hA_pos : ∀ i, i ≤ N → 0 < A i)
    (hrecord : ∀ i, i < N → A i ≤ A N)
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 0) (hm1 : m 1 = 0)
    (hm_rec : ∀ i, 1 ≤ i → i < N →
      Ksum A (i + 1) * m (i + 1) - Ksum A i * m i = A i * u i)
    (hstep : ∀ j, 1 ≤ j → j ≤ N →
      (u' j + u j * u j) - (u' (j - 1) + u (j - 1) * u (j - 1))
      = 2 * m j * (u j - u (j - 1))
        - ((Ksum A j * Ksum A j) / 4)
          * (1 / (A (j - 1) * A (j - 1)) - 1 / (A j * A j))) :
    (1 / 4 : Rat) * sumFin N (fun i => 1 - (A i * A i) / (A N * A N)) ≤ -u' N ∧
    0 ≤ (1 / 4 : Rat) * sumFin N (fun i => 1 - (A i * A i) / (A N * A N)) := by
  have hid := theorem_j1_curvature_identity A u u' m N hN
    (fun i hi => by have := hA_pos i hi; grind) hu0 hu'0 hm1 hm_rec hstep
  have hV : 0 ≤ Vform A u m N := vform_nonneg A u m N hA_pos
  have hAN_pos : 0 < A N := hA_pos N (Nat.le_refl N)
  have hAN2_pos : 0 < A N * A N := by
    have := Rat.mul_lt_mul_of_pos_left hAN_pos hAN_pos; grind
  have hAN2_neq : A N * A N ≠ 0 := by grind
  have hterm : ∀ i, i < N →
      0 ≤ 1 - (A i * A i) / (A N * A N) ∧
      1 - (A i * A i) / (A N * A N)
      ≤ (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
        * (1 / (A i * A i) - 1 / (A N * A N)) := by
    intro i hi
    have hAi_pos : 0 < A i := hA_pos i (Nat.le_of_lt hi)
    have hAi2_pos : 0 < A i * A i := by
      have := Rat.mul_lt_mul_of_pos_left hAi_pos hAi_pos; grind
    have hAi2_neq : A i * A i ≠ 0 := by grind
    have hAi_le : A i ≤ A N := hrecord i hi
    have hAi2_le : A i * A i ≤ A N * A N := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hAi_le (Rat.le_of_lt hAi_pos)
      have h2 := Rat.mul_le_mul_of_nonneg_right hAi_le (Rat.le_of_lt hAN_pos)
      exact Rat.le_trans h1 h2
    have hinv_AN2 : 0 ≤ (A N * A N)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hAN2_pos)
    have hinv_Ai2 : 0 ≤ (A i * A i)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hAi2_pos)
    have hfrac_le1 : (A i * A i) / (A N * A N) ≤ 1 := by
      rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_right hAi2_le hinv_AN2
      have hc : (A N * A N) * (A N * A N)⁻¹ = 1 := Rat.mul_inv_cancel _ hAN2_neq
      rw [hc] at hm; exact hm
    have hdiff_nn : 0 ≤ 1 / (A i * A i) - 1 / (A N * A N) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ 1 - (A i * A i) / (A N * A N) by grind) hinv_Ai2
      have hrew : (A i * A i)⁻¹ * (1 - (A i * A i) / (A N * A N))
          = 1 / (A i * A i) - 1 / (A N * A N) := by
        have hc : (A i * A i)⁻¹ * (A i * A i) = 1 := Rat.inv_mul_cancel _ hAi2_neq
        rw [Rat.div_def, Rat.div_def, Rat.div_def]
        grind
      rw [hrew] at hm; grind
    have hKi_nn : 0 ≤ Ksum A i :=
      Ksum_nonneg A i (fun j hj => Rat.le_of_lt (hA_pos j (by omega)))
    have hKdiff_ge : A i * A i ≤ Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i := by
      simp only [Ksum]
      have hcross : 0 ≤ 2 * Ksum A i * A i := by
        have := Rat.mul_le_mul_of_nonneg_right hKi_nn (Rat.le_of_lt hAi_pos); grind
      grind
    have hprod_le := Rat.mul_le_mul_of_nonneg_right hKdiff_ge hdiff_nn
    have heq_lhs : (A i * A i) * (1 / (A i * A i) - 1 / (A N * A N))
        = 1 - (A i * A i) / (A N * A N) := by
      have hc : (A i * A i) * (A i * A i)⁻¹ = 1 := Rat.mul_inv_cancel _ hAi2_neq
      rw [Rat.div_def, Rat.div_def, Rat.div_def]
      grind
    rw [heq_lhs] at hprod_le
    exact ⟨by grind, hprod_le⟩
  have hsum_nn : 0 ≤ sumFin N (fun i => 1 - (A i * A i) / (A N * A N)) :=
    sumFin_nonneg N _ (fun i hi => (hterm i hi).1)
  have hsum_le :
      sumFin N (fun i => 1 - (A i * A i) / (A N * A N))
      ≤ sumFin N (fun i =>
          (Ksum A (i + 1) * Ksum A (i + 1) - Ksum A i * Ksum A i)
          * (1 / (A i * A i) - 1 / (A N * A N))) :=
    sumFin_le_sumFin N _ _ (fun i hi => (hterm i hi).2)
  rw [hid]
  constructor <;> grind [Rat.div_def]

#print axioms re_w_one_sub_w_identity
#print axioms step_curvature_from_w
#print axioms delta_m_square_identity
#print axioms theorem_j1_curvature_identity
#print axioms vform_nonneg
#print axioms theorem_j1_record_lower_bound

end ConstrainedZeta.Vol05.CurvatureIdentity
