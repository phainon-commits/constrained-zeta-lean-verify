import Analysis.A5Exact

/-! Integer certificates for the one-dimensional thresholds, L = 2. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Finset
namespace A5Table

def scale (k : ℕ) := (2*k).factorial * (k+1).factorial

def weight (k j : ℕ) :=
  4^j * k * ((k+j).factorial / ((2*j).factorial * (k+j-2*j).factorial)) *
    (scale k / ((k+j) * (j+1)))

def terms (k q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => terms k q n j + weight k (j+1) * n^(j+1) * (q-n)^(k-(j+1))

def lhs (k q n : ℕ) := n * terms k q n k
def rhs (k q n : ℕ) := 2*q*scale k*(q-n)^k
def Q : ℕ := 281474976710656
def bracket (k n : ℕ) : Prop :=
  0 < n ∧ n+1 < Q ∧ lhs k Q n < rhs k Q n ∧ rhs k Q (n+1) < lhs k Q (n+1)

instance (k n : ℕ) : Decidable (bracket k n) := by unfold bracket; infer_instance

theorem terms_eq (k q n m : ℕ) :
    terms k q n m = ∑ i ∈ range m, weight k (i+1) * n^(i+1) * (q-n)^(k-(i+1)) := by
  induction m with
  | zero => simp [terms]
  | succ m ih => rw [terms, ih, sum_range_succ]

theorem weight_real {k j : ℕ} (hj : 0 < j) (hj' : j ≤ k) :
    (weight k j : ℝ) = (scale k : ℝ) * (coef k j / ((1+j).choose j : ℝ)) := by
  have hd : (k+j) * (j+1) ∣ scale k :=
    Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
      (Nat.dvd_factorial (by omega) (by omega))
  have ht : ((scale k / ((k+j)*(j+1)) : ℕ) : ℝ) * (↑(k+j : ℕ) * ↑(j+1 : ℕ)) = ↑(scale k) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hn : (↑(k+j : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : (↑(j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [weight, ← Nat.choose_eq_factorial_div_factorial (show 2*j ≤ k+j by omega), coef,
    Nat.add_comm 1 j, Nat.choose_succ_self_right]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linear_combination (k : ℝ) * ((k+j).choose (2*j) : ℝ) * ht

theorem lhs_real {q n : ℕ} (k : ℕ) (hn : n < q) :
    (lhs k q n : ℝ) = ((q:ℝ) * scale k * (↑q-↑n)^k) * a5Excess k (n/q) := by
  have hq : (0:ℝ) < q := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  have hx : (0:ℝ) < (q:ℝ) - n := sub_pos.mpr (by exact_mod_cast hn)
  have he : ((n:ℝ)/q) / (1 - (n:ℝ)/q) = (n:ℝ)/((q:ℝ)-n) := by
    have hr : (1:ℝ) - n/q = (↑q-↑n)/q := by rw [sub_div, div_self hq.ne']
    rw [hr, div_div_div_cancel_right₀ hq.ne']
  rw [lhs, terms_eq, Nat.cast_mul, Nat.cast_sum, a5Excess, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ht : i+1 ≤ k := mem_range.mp hi
  have hv := pow_add ((q:ℝ) - n) (k-(i+1)) (i+1)
  rw [Nat.sub_add_cancel ht] at hv
  rw [he, hv, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn.le,
    weight_real (Nat.succ_pos i) ht, div_pow]
  field_simp

theorem rhs_real {q n : ℕ} (k : ℕ) (hn : n < q) :
    (rhs k q n : ℝ) = ((q:ℝ) * scale k * (↑q-↑n)^k) * 2 := by
  simp only [rhs, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub hn.le]
  ring

theorem test_iff {k q n : ℕ} (hk : 0 < k) (hp : 0 < n) (hn : n < q) :
    fullRangePair k 2 ((n:ℝ)/q) ↔ lhs k q n ≤ rhs k q n := by
  have hq : (0:ℝ) < q := by exact_mod_cast hp.trans hn
  have hx : (0:ℝ) < (q:ℝ)-n := sub_pos.mpr (by exact_mod_cast hn)
  have hscale : 0 < scale k := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hf : (0:ℝ) < (q:ℝ)*scale k*(↑q-↑n)^k := by positivity
  have h1 : (n:ℝ)/q < 1 := (div_lt_one hq).mpr (by exact_mod_cast hn)
  rw [A5 hk (by positivity) h1 (by norm_num), a5_bound_iff hk (by norm_num),
    ← Nat.cast_le (α := ℝ), lhs_real k hn, rhs_real k hn, mul_le_mul_iff_right₀ hf]
  norm_num

def certified (k n : ℕ) : Prop :=
  ∃ t : ℝ, IsGreatest {x ∈ Set.Ioo (0:ℝ) 1 | fullRangePair k 2 x} t ∧
    (n:ℝ)/Q ≤ t ∧ t < (↑n+1)/Q

theorem sound {k n : ℕ} (hk : 0 < k) (hb : bracket k n) : certified k n := by
  obtain ⟨hp,hn,hl,hu⟩ := hb
  have hq : (0:ℝ) < Q := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  obtain ⟨t,ht,he,hmax⟩ := A5_maximum hk (by norm_num : (1:ℝ) < 2)
  have hlo : n < Q := (Nat.lt_succ_self n).trans hn
  have h1 : (n:ℝ)/Q < 1 := (div_lt_one hq).mpr (by exact_mod_cast hlo)
  have h2 : ((↑(n+1 : ℕ):ℝ)/Q) < 1 := (div_lt_one hq).mpr (by exact_mod_cast hn)
  refine ⟨t,hmax,hmax.2 ⟨⟨by positivity,h1⟩,(test_iff hk hp hlo).mpr hl.le⟩,?_⟩
  rw [← Nat.cast_add_one]
  by_contra! h
  have hg := (a5_le_iff_of_root hk (by norm_num) ht he ⟨by positivity,h2⟩).mpr h
  exact hu.not_ge ((test_iff hk (Nat.succ_pos n) hn).mp
    ((A5 hk (by positivity) h2 (by norm_num)).mpr hg))

theorem order1 : certified 1 206053984011466 := sound (by decide) (by decide +kernel)

theorem order2 : certified 2 121950170457316 := sound (by decide) (by decide +kernel)

theorem order4 : certified 4 59452018022533 := sound (by decide) (by decide +kernel)

theorem order8 : certified 8 25331687235526 := sound (by decide) (by decide +kernel)

theorem order16 : certified 16 9796621673826 := sound (by decide) (by decide +kernel)

theorem order32 : certified 32 3531167651416 := sound (by decide) (by decide +kernel)

theorem order64 : certified 64 1208683320978 := sound (by decide) (by decide +kernel)

end A5Table
end ConstrainedZeta.Hidden.Endpoint
