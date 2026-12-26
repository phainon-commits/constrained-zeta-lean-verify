import Analysis.EndpointLayer

/-! Piecewise linear hats on an equally spaced partition of the unit interval. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

noncomputable def hat (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  max (1 - |(n : ℝ) * t - i.val|) 0

theorem hat_unit (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : hat n i t ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) zero_le_one⟩

theorem hat_lip (n : ℕ) (i : Fin (n + 1)) : LipschitzWith (n : NNReal) (hat n i) := by
  have hraw : LipschitzWith (n : NNReal) (fun t : ℝ => 1 - |(n : ℝ) * t - i.val|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left, Real.dist_eq]
    calc
      _ ≤ |((n : ℝ) * x - i.val) - ((n : ℝ) * y - i.val)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = _ := by
        rw [show ((n : ℝ) * x - i.val) - ((n : ℝ) * y - i.val) = (n : ℝ) * (x - y) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← Real.dist_eq]
        norm_cast
  exact hraw.max_const 0

theorem hat_vertex {n : ℕ} (hn : 0 < n) (i j : Fin (n + 1)) :
    hat n i (j.val / (n : ℝ)) = if i = j then 1 else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hval : (n : ℝ) * (j.val / (n : ℝ)) = j.val := by field_simp [hn'.ne']
  rw [hat, hval]
  by_cases hij : i = j
  · subst j
    simp
  · rw [if_neg hij, max_eq_right]
    apply sub_nonpos.mpr
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith [le_abs_self ((j.val : ℝ) - i.val)]
    · have hcast : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      linarith [neg_le_abs ((j.val : ℝ) - i.val)]

/-- At most the two hats adjacent to the evaluation point contribute to the sum. -/
theorem hat_partition {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin (n + 1), hat n i t = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases ht₁ : t = 1
  · subst t
    let j : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hj : j.val / (n : ℝ) = 1 := div_self hn'.ne'
    have hhat (i : Fin (n + 1)) : hat n i 1 = if i = j then 1 else 0 := by
      simpa only [hj] using hat_vertex hn i j
    simp [hhat]
  · let v : ℝ := (n : ℝ) * t
    let k : ℕ := ⌊v⌋₊
    have hv₀ : 0 ≤ v := mul_nonneg hn'.le ht.1
    have hv₁ : v < n := by
      simpa only [mul_one, v] using mul_lt_mul_of_pos_left (lt_of_le_of_ne ht.2 ht₁) hn'
    have hk₀ : (k : ℝ) ≤ v := Nat.floor_le hv₀
    have hk₁ : v < (k : ℝ) + 1 := Nat.lt_floor_add_one v
    have hk : k < n := by exact_mod_cast hk₀.trans_lt hv₁
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    have hab : a ≠ b := by
      intro he
      have h := congrArg Fin.val he
      change k = k + 1 at h
      omega
    have hz (i : Fin (n + 1)) (hia : i ≠ a) (hib : i ≠ b) : hat n i t = 0 := by
      have hna : i.val ≠ k := fun he => hia (Fin.ext he)
      have hnb : i.val ≠ k + 1 := fun he => hib (Fin.ext he)
      change max (1 - |v - i.val|) 0 = 0
      apply max_eq_right
      apply sub_nonpos.mpr
      rcases (by omega : i.val + 1 ≤ k ∨ k + 2 ≤ i.val) with hlow | hhigh
      · have hcast : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast hlow
        linarith [le_abs_self (v - (i.val : ℝ))]
      · have hcast : (k : ℝ) + 2 ≤ i.val := by exact_mod_cast hhigh
        linarith [neg_le_abs (v - (i.val : ℝ))]
    have hsum : ∑ i : Fin (n + 1), hat n i t = hat n a t + hat n b t := by
      rw [← Finset.sum_pair (f := fun i => hat n i t) hab]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have h : ¬ (i = a ∨ i = b) := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
      exact hz i (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
    have ha : hat n a t = 1 - (v - k) := by
      change max (1 - |v - (k : ℝ)|) 0 = _
      rw [abs_of_nonneg (sub_nonneg.mpr hk₀), max_eq_left (by linarith)]
    have hb : hat n b t = v - k := by
      change max (1 - |v - ((k + 1 : ℕ) : ℝ)|) 0 = _
      rw [Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    rw [hsum, ha, hb]
    ring

end ConstrainedZeta.Hidden.Endpoint
