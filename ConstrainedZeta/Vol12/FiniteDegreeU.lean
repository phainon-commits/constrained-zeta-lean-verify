import Std

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace FiniteDegreeU

/-- Sum `f(0)` through `f(n-1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumRange f n + f n

private theorem sum_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ k, k < n → f k = g k) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem sum_le (f g : Nat → Nat) (n : Nat)
    (h : ∀ k, k < n → f k ≤ g k) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun k hk => h k (by omega))) (h n (by omega))

private theorem sum_length_mono (f : Nat → Nat) {l n : Nat} (hl : l ≤ n) :
    sumRange f l ≤ sumRange f n := by
  induction n with
  | zero => rw [show l = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases h : l ≤ n
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    · rw [show l = n+1 by omega]; exact Nat.le_refl _

private theorem sum_scale (a : Nat) (f : Nat → Nat) (n : Nat) :
    a * sumRange f n = sumRange (fun k => a * f k) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, Nat.mul_add, ih]

private theorem sum_head (f : Nat → Nat) (n : Nat) :
    sumRange f (n+1) = f 0 + sumRange (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange f (n+1) + f (n+1) = f 0 + (sumRange (fun k => f (k+1)) n + f (n+1))
    rw [ih, Nat.add_assoc]

private theorem sum_reverse (f : Nat → Nat) (n : Nat) :
    sumRange (fun k => f (n-1-k)) n = sumRange f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change sumRange (fun k => f (n-k)) n + f (n-n) = sumRange f (n+1)
    have h : sumRange (fun k => f (n-k)) n = sumRange (fun k => f (k+1)) n := by
      calc
        _ = sumRange (fun k => f ((n-1-k)+1)) n := by
          apply sum_congr
          intro k hk
          rw [show n-k = (n-1-k)+1 by omega]
        _ = _ := ih (fun k => f (k+1))
    rw [h, Nat.sub_self, sum_head, Nat.add_comm]

def d (j : Nat) : Nat := j * (j-1) / 2

private def tri : Nat → Nat
  | 0 => 0
  | j+1 => tri j + j

private theorem twice_tri (j : Nat) : 2 * tri j = j * (j-1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [tri, Nat.mul_add, ih]
    cases j with
    | zero => decide
    | succ k => simp only [Nat.succ_sub_one]; grind

private theorem d_eq_tri (j : Nat) : d j = tri j := by
  have h := twice_tri j
  unfold d
  omega

theorem twice_d (j : Nat) : 2 * d j = j * (j-1) := by
  rw [d_eq_tri, twice_tri]

private theorem d_mono {j k : Nat} (h : j ≤ k) : d j ≤ d k := by
  have e := Nat.mul_le_mul h (show j-1 ≤ k-1 by omega)
  have hj := twice_d j
  have hk := twice_d k
  omega

private def progression (m k : Nat) : Nat := (m+1+2*k)*(m+2*k) + 2

private theorem first_sum (n : Nat) :
    3 * sumRange (fun k => (k+1)*k) n + n = n^3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [sumRange]
    calc
      _ = (3 * sumRange (fun k => (k+1)*k) n + n) + (3*((n+1)*n)+1) := by grind
      _ = (n+1)^3 := by rw [ih]; grind

private theorem second_sum (m n : Nat) :
    3 * sumRange (progression m) n + 3*n*m + 3*n^2 =
      3*n*m^2 + 5*n + 6*m*n^2 + 4*n^3 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    calc
      _ = (3 * sumRange (progression m) n + 3*n*m + 3*n^2)
          + (3*progression m n + 3*m + 6*n + 3) := by grind
      _ = _ := by rw [ih]; unfold progression; grind

/-- The degree polynomial with the factor 2 already distributed through the sums. -/
theorem degree_cleared (m : Nat) :
    30*m^2 + 3*(sumRange (fun k => (k+1)*k) (5*m) + sumRange (progression m) (2*m)) =
      187*m^3 + 12*m^2 + 5*m := by
  have e1 := first_sum (5*m)
  have e2 := second_sum m (2*m)
  apply Nat.add_right_cancel (m := 18*m^2+5*m)
  calc
    _ = (3*sumRange (fun k => (k+1)*k) (5*m) + 5*m)
        + (3*sumRange (progression m) (2*m) + 3*(2*m)*m + 3*(2*m)^2)
        + 30*m^2 := by grind
    _ = _ := by rw [e1,e2]; grind

/-- The formula of Section U.3, with the unpaired terms in descending order. -/
theorem degree_sum (m : Nat) :
    2*(15*m^2 + 3*(sumRange (fun k => d (k+1)) (5*m)
      + sumRange (fun k => d (5*m-2*(k+1)+1)+1) (2*m))) =
      187*m^3 + 12*m^2 + 5*m := by
  have h1 : 2 * sumRange (fun k => d (k+1)) (5*m) = sumRange (fun k => (k+1)*k) (5*m) := by
    rw [sum_scale]
    apply sum_congr
    intro k _
    rw [twice_d]
    simp
  have hrev : sumRange (fun k => d (5*m-2*(k+1)+1)+1) (2*m) =
      sumRange (fun k => d (m+1+2*k)+1) (2*m) := by
    calc
      _ = sumRange (fun k => d (m+1+2*(2*m-1-k))+1) (2*m) := by
        apply sum_congr
        intro k hk
        rw [show 5*m-2*(k+1)+1 = m+1+2*(2*m-1-k) by omega]
      _ = _ := sum_reverse (fun k => d (m+1+2*k)+1) (2*m)
  have h2 : 2 * sumRange (fun k => d (m+1+2*k)+1) (2*m) = sumRange (progression m) (2*m) := by
    rw [sum_scale]
    apply sum_congr
    intro k _
    rw [Nat.mul_add, twice_d]
    have e : m+1+2*k-1 = m+2*k := by omega
    simp [progression,e]
  rw [hrev]
  calc
    _ = 30*m^2 + 3*(2*sumRange (fun k => d (k+1)) (5*m)
            + 2*sumRange (fun k => d (m+1+2*k)+1) (2*m)) := by grind
    _ = _ := by rw [h1,h2,degree_cleared]

/-- The same sum with multiplicity two instead of three. -/
theorem degree_sum_two (m : Nat) :
    3*(15*m^2 + 2*(sumRange (fun k => d (k+1)) (5*m)
      + sumRange (fun k => d (5*m-2*(k+1)+1)+1) (2*m))) =
      187*m^3 + 27*m^2 + 5*m := by
  calc
    _ = 2*(15*m^2 + 3*(sumRange (fun k => d (k+1)) (5*m)
          + sumRange (fun k => d (5*m-2*(k+1)+1)+1) (2*m))) + 15*m^2 := by grind
    _ = _ := by rw [degree_sum]; grind

/-- The `k+1`-st selected prefix lies at most at `n-2(k+1)+1`. -/
theorem prefix_index {n count : Nat} (i : Nat → Nat)
    (last : 0 < count → i 0 + 1 ≤ n) (gap : ∀ j, j+1 < count → i (j+1)+2 ≤ i j)
    (k : Nat) (hk : k < count) : i k + 2*k + 1 ≤ n := by
  induction k with
  | zero => simpa using last hk
  | succ k ih =>
    have e := ih (by omega)
    have e' := gap k hk
    omega

/-- The extra sum over all actual unpaired prefixes is bounded by the advertised list. -/
theorem unpaired_sum_bound {m n count : Nat} (i : Nat → Nat)
    (hn : n ≤ 5*m) (hc : count ≤ 2*m) (last : 0 < count → i 0+1 ≤ n)
    (gap : ∀ j, j+1 < count → i (j+1)+2 ≤ i j) :
    sumRange (fun k => d (i k)+1) count ≤
      sumRange (fun k => d (5*m-2*(k+1)+1)+1) (2*m) := by
  apply Nat.le_trans _ (sum_length_mono _ hc)
  apply sum_le
  intro k hk
  have e := prefix_index i last gap k hk
  exact Nat.add_le_add_right (d_mono (by omega)) 1

/-- Both Wronskian-count arithmetic bounds before subtracting one for the segments. -/
theorem prefix_cost_bounds {m n count segments : Nat} (i : Nat → Nat)
    (hn : n ≤ 5*m) (hc : count ≤ 2*m) (hs : segments ≤ 3*m)
    (last : 0 < count → i 0+1 ≤ n) (gap : ∀ j, j+1 < count → i (j+1)+2 ≤ i j) :
    let cost := sumRange (fun k => d (k+1)) n + sumRange (fun k => d (i k)+1) count
    2*(n*segments+3*cost) ≤ 187*m^3+12*m^2+5*m ∧
      3*(n*segments+2*cost) ≤ 187*m^3+27*m^2+5*m := by
  dsimp only
  have hseg : n*segments ≤ 15*m^2 := calc
    _ ≤ (5*m)*(3*m) := Nat.mul_le_mul hn hs
    _ = _ := by grind
  have hsum := Nat.add_le_add (sum_length_mono (fun k => d (k+1)) hn)
    (unpaired_sum_bound i hn hc last gap)
  constructor
  · exact Nat.le_trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add hseg (Nat.mul_le_mul_left 3 hsum)))
      (Nat.le_of_eq (degree_sum m))
  · exact Nat.le_trans
      (Nat.mul_le_mul_left 3 (Nat.add_le_add hseg (Nat.mul_le_mul_left 2 hsum)))
      (Nat.le_of_eq (degree_sum_two m))

#print axioms twice_d
#print axioms degree_cleared
#print axioms degree_sum
#print axioms degree_sum_two
#print axioms prefix_index
#print axioms unpaired_sum_bound
#print axioms prefix_cost_bounds

end FiniteDegreeU
