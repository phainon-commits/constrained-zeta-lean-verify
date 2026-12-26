import Analysis.HiddenModel

/-! The one-dimensional geometry of the continuous models in Volume 2B §2.
A slot has an open support interval of radius `rho N`, with an inner plateau
of radius `rho N / 2`. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open Finset
noncomputable section

def rho (N : ℕ) : ℝ := 1 / (4 * ((N : ℝ) + 1))

def center {N : ℕ} (j : Fin N) : ℝ := (4 * (j.val : ℝ) + 2) * rho N

def bump (h y : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |y| / h))

def slab {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ) : ℝ :=
  rho N / 2 * (1 + ∑ j, (if i ∈ A j then (1 : ℝ) else -1) * bump (rho N) (x - center j))

theorem rho_pos (N : ℕ) : 0 < rho N := by
  unfold rho
  positivity

theorem rho_lt_one (N : ℕ) : rho N < 1 := by
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold rho
  rw [div_lt_one (by positivity)]
  linarith

theorem center_sub_rho_nonneg {N : ℕ} (j : Fin N) : 0 ≤ center j - rho N := by
  unfold center
  have hj : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  nlinarith [(rho_pos N).le, mul_nonneg hj (rho_pos N).le]

theorem center_add_rho_le_one {N : ℕ} (j : Fin N) : center j + rho N ≤ 1 := by
  have hj : (j.val : ℝ) ≤ N := by exact_mod_cast j.isLt.le
  have hnorm : (4 * ((N : ℝ) + 1)) * rho N = 1 := by
    unfold rho
    rw [one_div, mul_inv_cancel₀ (by positivity)]
  unfold center
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (rho_pos N).le, (rho_pos N).le]

theorem bump_nonneg (h y : ℝ) : 0 ≤ bump h y := le_max_left _ _

theorem bump_le_one (h y : ℝ) : bump h y ≤ 1 := max_le (by norm_num) (min_le_left _ _)

theorem bump_eq_zero_of_le {h y : ℝ} (hh : 0 < h) (hy : h ≤ |y|) :
    bump h y = 0 := by
  unfold bump
  apply max_eq_left
  apply (min_le_right _ _).trans
  have hb : 2 ≤ 2 * |y| / h := (le_div_iff₀ hh).mpr (by linarith)
  linarith

theorem bump_eq_one_iff {h y : ℝ} (hh : 0 < h) : bump h y = 1 ↔ |y| ≤ h / 2 := by
  constructor
  · intro hb
    have hc : 1 ≤ 2 - 2 * |y| / h := by
      by_contra! hlt
      have : bump h y < 1 := max_lt (by norm_num) ((min_le_right _ _).trans_lt hlt)
      linarith
    have hd : 2 * |y| / h ≤ 1 := by linarith
    have he := (div_le_iff₀ hh).mp hd
    linarith
  · intro hb
    have hc : 2 * |y| / h ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
    unfold bump
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem clamp_sub_le {u v D : ℝ} (hD : 0 ≤ D) (huv : u - v ≤ D) :
    max 0 (min 1 u) - max 0 (min 1 v) ≤ D := by
  have hmin : min 1 u - min 1 v ≤ D := by
    by_cases hv : v ≤ 1
    · rw [min_eq_right hv]
      linarith [min_le_right 1 u]
    · rw [min_eq_left (le_of_not_ge hv)]
      linarith [min_le_left 1 u]
  by_cases hu : 0 ≤ min 1 u
  · rw [max_eq_right hu]
    linarith [le_max_right 0 (min 1 v)]
  · rw [max_eq_left (le_of_not_ge hu)]
    linarith [le_max_left 0 (min 1 v)]

private theorem abs_sub_abs_bound (x y : ℝ) : |x| - |y| ≤ |x - y| := by
  have h := abs_add_le (x - y) y
  rw [sub_add_cancel] at h
  linarith

theorem bump_lipschitz {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    |bump h x - bump h y| ≤ 2 * |x - y| / h := by
  have hD : 0 ≤ 2 * |x - y| / h := by positivity
  have hxy : (2 - 2 * |x| / h) - (2 - 2 * |y| / h) ≤ 2 * |x - y| / h := by
    rw [show (2 - 2 * |x| / h) - (2 - 2 * |y| / h) = 2 * (|y| - |x|) / h by ring]
    apply div_le_div_of_nonneg_right _ hh.le
    rw [← abs_sub_comm y x]
    linarith [abs_sub_abs_bound y x]
  have hyx : (2 - 2 * |y| / h) - (2 - 2 * |x| / h) ≤ 2 * |x - y| / h := by
    rw [show (2 - 2 * |y| / h) - (2 - 2 * |x| / h) = 2 * (|x| - |y|) / h by ring]
    apply div_le_div_of_nonneg_right _ hh.le
    linarith [abs_sub_abs_bound x y]
  have hyx' : bump h y - bump h x ≤ 2 * |x - y| / h := clamp_sub_le hD hyx
  exact abs_le.mpr ⟨by linarith, clamp_sub_le hD hxy⟩

private theorem centers_sep {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    4 * rho N ≤ |center j - center k| := by
  have hvals : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hgap : 1 ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
    rcases lt_or_gt_of_ne hvals with h | h
    · have h' : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [show center j - center k = (4 * rho N) * ((j.val : ℝ) - (k.val : ℝ)) by
    unfold center
    ring, abs_mul, abs_of_pos (mul_pos (by norm_num) (rho_pos N))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num) (rho_pos N).le)

private theorem centers_le_dist {N : ℕ} (j k : Fin N) (x y : ℝ) :
    |center j - center k| ≤ |x - center j| + |x - y| + |y - center k| := by
  have hp := abs_add_le (center j - x) (x - y)
  have hq := abs_add_le ((center j - x) + (x - y)) (y - center k)
  rw [show (center j - x) + (x - y) + (y - center k) = center j - center k by ring] at hq
  rw [abs_sub_comm (center j) x] at hp
  linarith

theorem active_index_unique {N : ℕ} {x : ℝ} {j k : Fin N}
    (hj : |x - center j| < rho N) (hk : |x - center k| < rho N) : j = k := by
  by_contra h
  have hsep := centers_sep h
  have hdist := centers_le_dist j k x x
  rw [sub_self, abs_zero, add_zero] at hdist
  linarith [rho_pos N]

private theorem slab_eq_slot_of_other_inactive {N : ℕ}
    (A : Fin N → Labels) (i : ℕ) (x : ℝ) (j : Fin N)
    (hx : ∀ k, k ≠ j → rho N ≤ |x - center k|) :
    slab A i x = rho N / 2 *
      (1 + (if i ∈ A j then (1 : ℝ) else -1) * bump (rho N) (x - center j)) := by
  unfold slab
  rw [Finset.sum_eq_single j]
  · intro k _ hkj
    rw [bump_eq_zero_of_le (rho_pos N) (hx k hkj), mul_zero]
  · simp

theorem slab_eq_active {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ) (j : Fin N)
    (hx : |x - center j| < rho N) :
    slab A i x = rho N / 2 *
      (1 + (if i ∈ A j then (1 : ℝ) else -1) * bump (rho N) (x - center j)) :=
  slab_eq_slot_of_other_inactive A i x j
    (fun _ hkj => le_of_not_gt (fun hk => hkj (active_index_unique hk hx)))

theorem slab_eq_inactive {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ)
    (hx : ∀ j : Fin N, rho N ≤ |x - center j|) : slab A i x = rho N / 2 := by
  unfold slab
  simp [fun j : Fin N => bump_eq_zero_of_le (rho_pos N) (hx j)]

theorem slab_eq_at_plateau {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ) (j : Fin N)
    (hx : |x - center j| ≤ rho N / 2) :
    slab A i x = if i ∈ A j then rho N else 0 := by
  rw [slab_eq_active A i x j (by linarith [rho_pos N]), (bump_eq_one_iff (rho_pos N)).mpr hx]
  split_ifs <;> ring

private theorem slab_baseline_bounds {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ) :
    0 ≤ slab A i x ∧ slab A i x ≤ rho N := by
  by_cases hx : ∃ j : Fin N, |x - center j| < rho N
  · obtain ⟨j, hj⟩ := hx
    rw [slab_eq_active A i x j hj]
    have h := bump_nonneg (rho N) (x - center j)
    have h' := bump_le_one (rho N) (x - center j)
    have hfac : 0 ≤ 1 + (if i ∈ A j then (1 : ℝ) else -1) * bump (rho N) (x - center j) ∧
        1 + (if i ∈ A j then (1 : ℝ) else -1) * bump (rho N) (x - center j) ≤ 2 := by
      split_ifs <;> constructor <;> linarith
    refine ⟨mul_nonneg (div_nonneg (rho_pos N).le (by norm_num)) hfac.1, ?_⟩
    calc
      _ ≤ rho N / 2 * 2 := mul_le_mul_of_nonneg_left hfac.2 (div_nonneg (rho_pos N).le (by norm_num))
      _ = _ := by ring
  · rw [slab_eq_inactive A i x (fun j => le_of_not_gt (fun hj => hx ⟨j, hj⟩))]
    constructor <;> linarith [rho_pos N]

theorem slab_nonneg {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ) : 0 ≤ slab A i x :=
  (slab_baseline_bounds A i x).1

theorem slab_le_rho {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x : ℝ) : slab A i x ≤ rho N :=
  (slab_baseline_bounds A i x).2

private theorem slab_slope_for_slot {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x y : ℝ) (j : Fin N)
    (hx : ∀ k, k ≠ j → rho N ≤ |x - center k|)
    (hy : ∀ k, k ≠ j → rho N ≤ |y - center k|) :
    |slab A i x - slab A i y| ≤ |x - y| := by
  rw [slab_eq_slot_of_other_inactive A i x j hx, slab_eq_slot_of_other_inactive A i y j hy]
  let c : ℝ := if i ∈ A j then 1 else -1
  let p := bump (rho N) (x - center j)
  let q := bump (rho N) (y - center j)
  change |rho N / 2 * (1 + c * p) - rho N / 2 * (1 + c * q)| ≤ |x - y|
  have hc : |c| = 1 := by dsimp [c]; split_ifs <;> norm_num
  rw [show rho N / 2 * (1 + c * p) - rho N / 2 * (1 + c * q) =
    rho N / 2 * (c * (p - q)) by ring, abs_mul, abs_mul, hc, one_mul, abs_of_pos (div_pos (rho_pos N) (by norm_num))]
  have h := bump_lipschitz (rho_pos N) (x - center j) (y - center j)
  rw [show (x - center j) - (y - center j) = x - y by ring] at h
  calc
    _ ≤ rho N / 2 * (2 * |x - y| / rho N) := mul_le_mul_of_nonneg_left h (div_nonneg (rho_pos N).le (by norm_num))
    _ = _ := by field_simp [(rho_pos N).ne']

theorem slab_lipschitz {N : ℕ} (A : Fin N → Labels) (i : ℕ) (x y : ℝ) :
    |slab A i x - slab A i y| ≤ |x - y| := by
  have hothers (z : ℝ) (j : Fin N) (hj : |z - center j| < rho N) :
      ∀ k, k ≠ j → rho N ≤ |z - center k| :=
    fun k hkj => le_of_not_gt (fun hk => hkj (active_index_unique hk hj))
  by_cases hx : ∃ j : Fin N, |x - center j| < rho N
  · obtain ⟨j, hj⟩ := hx
    by_cases hy : ∃ k : Fin N, |y - center k| < rho N
    · obtain ⟨k, hk⟩ := hy
      by_cases hjk : j = k
      · subst k
        exact slab_slope_for_slot A i x y j (hothers x j hj) (hothers y j hk)
      · have hsep := centers_sep hjk
        have hdist := centers_le_dist j k x y
        have hxy : rho N ≤ |x - y| := by linarith [rho_pos N]
        apply le_trans _ hxy
        exact abs_le.mpr ⟨by linarith [slab_nonneg A i x, slab_le_rho A i y],
          by linarith [slab_le_rho A i x, slab_nonneg A i y]⟩
    · exact slab_slope_for_slot A i x y j (hothers x j hj)
        (fun k _ => le_of_not_gt (fun hk => hy ⟨k, hk⟩))
  · by_cases hy : ∃ k : Fin N, |y - center k| < rho N
    · obtain ⟨k, hk⟩ := hy
      exact slab_slope_for_slot A i x y k (fun j _ => le_of_not_gt (fun hj => hx ⟨j, hj⟩))
        (hothers y k hk)
    · rw [slab_eq_inactive A i x (fun j => le_of_not_gt (fun hj => hx ⟨j, hj⟩)),
        slab_eq_inactive A i y (fun k => le_of_not_gt (fun hk => hy ⟨k, hk⟩)),
        sub_self, abs_zero]
      exact abs_nonneg _

private theorem sum_slot_sign {U H : Labels} {b : ℕ} (hu : U.card = 2 * b)
    (hH : H ∈ U.powersetCard b) :
    ∑ i ∈ U, (if i ∈ H then (1 : ℝ) else -1) = 0 := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hH
  have hfilter : U.filter (· ∈ H) = H := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  have hfilter' : U.filter (· ∉ H) = U \ H := by
    ext i
    simp
  have hc : (U \ H).card = b := by rw [card_sdiff_of_subset hsub, hu, hcard]; omega
  rw [sum_ite, hfilter, hfilter', sum_const, sum_const, hcard, hc]
  simp

theorem slab_sum {N b : ℕ} {U : Labels} (A : Fin N → Labels) (hu : U.card = 2 * b)
    (hA : ∀ j, A j ∈ U.powersetCard b) (x : ℝ) :
    ∑ i ∈ U, slab A i x = (U.card : ℝ) * (rho N / 2) := by
  have hsum : (∑ i ∈ U, ∑ j, (if i ∈ A j then (1 : ℝ) else -1) *
      bump (rho N) (x - center j)) = 0 := by
    rw [Finset.sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul, sum_slot_sign hu (hA j), zero_mul]
  simp only [slab, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hsum, add_zero, mul_one]
  ring

theorem center_mem_Icc {N : ℕ} (j : Fin N) : center j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [center_sub_rho_nonneg j, rho_pos N],
   by linarith [center_add_rho_le_one j, rho_pos N]⟩

theorem slab_zero_of_disjoint {N : ℕ} (A : Fin N → Labels) {S : Labels}
    (j : Fin N) (hd : Disjoint S (A j)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ S, slab A i x = 0 := by
  refine ⟨center j, center_mem_Icc j, fun i hi => ?_⟩
  rw [slab_eq_at_plateau A i (center j) j (by simpa using (div_nonneg (rho_pos N).le (by norm_num))),
    if_neg (fun ha => Finset.disjoint_left.mp hd hi ha)]

theorem slab_cover_iff {N : ℕ} (A : Fin N → Labels) (S : Labels) (hN : 0 < N) :
    (∀ j, ¬ Disjoint S (A j)) ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i ∈ S, rho N / 2 ≤ slab A i x) := by
  constructor
  · intro hs x _
    by_cases hx : ∃ j : Fin N, |x - center j| < rho N
    · obtain ⟨j, hj⟩ := hx
      obtain ⟨i, hi, ha⟩ := Finset.not_disjoint_iff.mp (hs j)
      refine ⟨i, hi, ?_⟩
      rw [slab_eq_active A i x j hj, if_pos ha, one_mul]
      have h := bump_nonneg (rho N) (x - center j)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + bump (rho N) (x - center j) by linarith)
          (div_nonneg (rho_pos N).le (by norm_num))
    · obtain ⟨i, hi, _⟩ := Finset.not_disjoint_iff.mp (hs ⟨0, hN⟩)
      exact ⟨i, hi, by rw [slab_eq_inactive A i x (fun j => le_of_not_gt (fun hj => hx ⟨j, hj⟩))]⟩
  · intro hc j hd
    obtain ⟨x, hx, hz⟩ := slab_zero_of_disjoint A j hd
    obtain ⟨i, hi, hbound⟩ := hc x hx
    rw [hz i hi] at hbound
    linarith [rho_pos N]

end
end ConstrainedZeta.Hidden
