import Analysis.B6Base

/-! Volume II, B6. The sharp sequence bound from nonpositive third differences. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6

private def second (u : ℕ → ℝ) (r : ℕ) : ℝ :=
  u (r + 2) - 2 * u (r + 1) + u r

private def weight (u : ℕ → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) * u (r + 1) - ((r : ℝ) + 1) * u r

private noncomputable def normalized (u : ℕ → ℝ) (r : ℕ) : ℝ :=
  u r / (r : ℝ)

private theorem weight_succ (u : ℕ → ℝ) (r : ℕ) :
    weight u (r + 1) = weight u r + ((r : ℝ) + 1) * second u r := by
  unfold weight second
  push_cast
  ring

-- The weighted average of earlier second differences is at least the next one.
private theorem weight_lower {u : ℕ → ℝ} {l : ℕ} (h0 : u 0 = 0)
    (ht : Third l u) (r : ℕ) (hr : r + 2 ≤ l) :
    (r : ℝ) * ((r : ℝ) + 1) * second u r ≤ 2 * weight u r := by
  induction r with
  | zero => simp [weight, h0]
  | succ r ih =>
    have hthird := ht r (by omega)
    have hsecond : second u (r + 1) ≤ second u r := by
      unfold second
      linarith only [hthird]
    have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hmul := mul_nonneg
      (mul_nonneg (show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity)
        (show (0 : ℝ) ≤ (r : ℝ) + 2 by positivity)) (sub_nonneg.mpr hsecond)
    have hprev := ih (by omega)
    rw [weight_succ]
    push_cast
    nlinarith only [hprev, hmul]

private theorem normalized_step_eq (u : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    normalized u (r + 1) - normalized u r =
      weight u r / ((r : ℝ) * ((r : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hsucc : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  unfold normalized weight
  push_cast
  field_simp [ne_of_gt hpos, ne_of_gt hsucc]

private theorem normalized_step_succ {u : ℕ → ℝ} {l r : ℕ} (h0 : u 0 = 0)
    (ht : Third l u) (hr : 1 ≤ r) (hbound : r + 2 ≤ l) :
    normalized u (r + 2) - normalized u (r + 1) ≤
      normalized u (r + 1) - normalized u r := by
  have hpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hi := weight_lower h0 ht r hbound
  have hprod : (r : ℝ) * weight u (r + 1) ≤ ((r : ℝ) + 2) * weight u r := by
    rw [weight_succ]
    nlinarith only [hi]
  have hx := mul_le_mul_of_nonneg_right hprod (show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity)
  rw [show r + 2 = (r + 1) + 1 by rfl, normalized_step_eq u (r + 1) (by omega),
    normalized_step_eq u r hr]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hx]

private theorem normalized_step_le {u : ℕ → ℝ} {l a b : ℕ} (h0 : u 0 = 0)
    (ht : Third l u) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b + 1 ≤ l) :
    normalized u (b + 1) - normalized u b ≤ normalized u (a + 1) - normalized u a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (normalized_step_succ h0 ht (by omega) (by omega)).trans (ih (by omega))

private theorem interval_upper {h : ℕ → ℝ} {a b : ℕ} {s : ℝ} (hab : a ≤ b)
    (hs : ∀ i, a ≤ i → i < b → h (i + 1) - h i ≤ s) :
    h b - h a ≤ ((b : ℝ) - a) * s := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev := ih (fun i hai hib => hs i hai (by omega))
    have hlast := hs b hab (by omega)
    push_cast
    linarith only [hprev, hlast]

private theorem normalized_secant {u : ℕ → ℝ} {l k j : ℕ}
    (h0 : u 0 = 0) (ht : Third l u) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ l) :
    normalized u l ≤ normalized u k +
      ((l : ℝ) - k) * ((normalized u k - normalized u j) / ((k : ℝ) - j)) := by
  by_cases hkl : k = l
  · subst l
    simp
  let d := normalized u (k + 1) - normalized u k
  have hlo := interval_upper (h := fun r => -normalized u r) (s := -d) (le_of_lt hjk)
    (fun i hji hik => by
      have hi := normalized_step_le h0 ht (show 1 ≤ i by omega)
        (show i ≤ k by omega) (show k + 1 ≤ l by omega)
      dsimp only [d]
      linarith only [hi])
  have hhi := interval_upper (h := normalized u) (s := d) hk
    (fun i hki hil => normalized_step_le h0 ht (show 1 ≤ k by omega) hki (by omega))
  have hgap : (0 : ℝ) < (k : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjk)
  have hsec : d ≤ (normalized u k - normalized u j) / ((k : ℝ) - j) :=
    (le_div_iff₀ hgap).2 (by linarith only [hlo])
  have hspan : (0 : ℝ) ≤ (l : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  have hmul := mul_le_mul_of_nonneg_left hsec hspan
  linarith only [hhi, hmul]

theorem seq_upper {u : ℕ → ℝ} {l k j : ℕ} {ε : ℝ}
    (h0 : u 0 = 0) (ht : Third l u) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ l)
    (uj : |u j| ≤ ε) (uk : |u k| ≤ ε) : u l ≤ coeff l k j * ε := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hgap : (0 : ℝ) < (k : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjk)
  have hspan : (0 : ℝ) ≤ (l : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  have hku : normalized u k ≤ ε / (k : ℝ) :=
    div_le_div_of_nonneg_right (abs_le.mp uk).2 hkpos.le
  have hjl : -(ε / (j : ℝ)) ≤ normalized u j := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp uj).1 hjpos.le
  have hquot : (normalized u k - normalized u j) / ((k : ℝ) - j) ≤ slope k j * ε := by
    apply (div_le_iff₀ hgap).2
    have heq : slope k j * ε * ((k : ℝ) - j) = ε / (k : ℝ) + ε / (j : ℝ) := by
      calc
        _ = (slope k j * ((k : ℝ) - j)) * ε := by ring
        _ = _ := by
          unfold slope
          rw [div_mul_cancel₀ _ (ne_of_gt hgap)]
          ring
    rw [heq]
    linarith only [hku, hjl]
  have hsec := normalized_secant h0 ht hj hjk hk
  have hmul := mul_le_mul_of_nonneg_left hquot hspan
  calc
    u l = normalized u l * l := (div_mul_cancel₀ _ (ne_of_gt hlpos)).symm
    _ ≤ (ε / (k : ℝ) + ((l : ℝ) - k) * (slope k j * ε)) * l :=
      mul_le_mul_of_nonneg_right (by linarith only [hsec, hku, hmul]) hlpos.le
    _ = coeff l k j * ε := by unfold coeff; ring

end ConstrainedZeta.Hidden.B6
