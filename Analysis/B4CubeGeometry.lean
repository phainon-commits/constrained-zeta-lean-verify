import Analysis.ZetaBridge

/-! Equal-radius cells in the sup metric of a finite product of real lines. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open Finset
noncomputable section

variable {d q N : ℕ}

private def gridIndex (hc : N ≤ q ^ d) : Fin N ↪ (Fin d → Fin q) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hc))

def gridCenter (hc : N ≤ q ^ d) (j : Fin N) : Point d :=
  fun c => center (gridIndex hc j c)

private theorem gridCenter_sep (hc : N ≤ q ^ d) {j k : Fin N} (hjk : j ≠ k) :
    4 * rho q ≤ dist (gridCenter hc j) (gridCenter hc k) := by
  classical
  have hn : gridIndex hc j ≠ gridIndex hc k := fun h => hjk ((gridIndex hc).injective h)
  have hex : ∃ c, gridIndex hc j c ≠ gridIndex hc k c := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨c, hc'⟩ := hex
  apply le_trans _ (dist_le_pi_dist (gridCenter hc j) (gridCenter hc k) c)
  let a := gridIndex hc j c
  let b := gridIndex hc k c
  have hab : a.val ≠ b.val := fun h => hc' (Fin.ext h)
  have hgap : 1 ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have h' : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  change 4 * rho q ≤ dist (center a) (center b)
  rw [Real.dist_eq, show center a - center b = (4 * rho q) * ((a.val : ℝ) - (b.val : ℝ)) by
    unfold center
    ring, abs_mul, abs_of_pos (mul_pos (by norm_num) (rho_pos q))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num) (rho_pos q).le)

theorem gridCenter_mem_cube (hc : N ≤ q ^ d) (j : Fin N) : gridCenter hc j ∈ cube d :=
  Set.mem_pi.mpr fun c _ => center_mem_Icc (gridIndex hc j c)

theorem grid_active_mem_cube (hc : N ≤ q ^ d) {x : Point d} {j : Fin N}
    (hx : dist x (gridCenter hc j) < rho q) : x ∈ cube d := by
  apply Set.mem_pi.mpr
  intro c _
  have hb := (dist_le_pi_dist x (gridCenter hc j) c).trans_lt hx
  change dist (x c) (center (gridIndex hc j c)) < rho q at hb
  rw [Real.dist_eq] at hb
  have h := abs_lt.mp hb
  have h0 := center_sub_rho_nonneg (gridIndex hc j c)
  have h1 := center_add_rho_le_one (gridIndex hc j c)
  exact ⟨by linarith, by linarith⟩

private theorem grid_centers_le_dist (hc : N ≤ q ^ d) (j k : Fin N) (x y : Point d) :
    dist (gridCenter hc j) (gridCenter hc k) ≤
      dist x (gridCenter hc j) + dist x y + dist y (gridCenter hc k) := by
  have h₁ := dist_triangle (gridCenter hc j) x y
  rw [dist_comm (gridCenter hc j) x] at h₁
  linarith [dist_triangle (gridCenter hc j) y (gridCenter hc k)]

theorem grid_active_unique (hc : N ≤ q ^ d) {x : Point d} {j k : Fin N}
    (hj : dist x (gridCenter hc j) < rho q) (hk : dist x (gridCenter hc k) < rho q) :
    j = k := by
  by_contra h
  have hsep := gridCenter_sep hc h
  have hdist := grid_centers_le_dist hc j k x x
  rw [dist_self, add_zero] at hdist
  linarith [rho_pos q]

theorem bump_dist_eq_zero {x y : Point d} (hy : rho q ≤ dist x y) :
    bump (rho q) (dist x y) = 0 :=
  bump_eq_zero_of_le (rho_pos q) (by simpa only [abs_of_nonneg dist_nonneg] using hy)

def cubeLocal (q : ℕ) (D : Labels) (r : ℝ) (i : ℕ) : ℝ :=
  rho q / 2 * (1 + (if i ∈ D then (1 : ℝ) else -1) * bump (rho q) r)

def cubeViol (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d) : ℝ :=
  rho q / 2 *
    (1 + ∑ j, (if i ∈ A j then (1 : ℝ) else -1) * bump (rho q) (dist x (gridCenter hc j)))

private theorem cubeViol_eq_slot (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) (j : Fin N) (hx : ∀ k, k ≠ j → rho q ≤ dist x (gridCenter hc k)) :
    cubeViol hc A i x = cubeLocal q (A j) (dist x (gridCenter hc j)) i := by
  unfold cubeViol cubeLocal
  rw [Finset.sum_eq_single j]
  · intro k _ hkj
    rw [bump_dist_eq_zero (hx k hkj), mul_zero]
  · simp

private theorem grid_inactive_other (hc : N ≤ q ^ d) {x : Point d} {j : Fin N}
    (hj : dist x (gridCenter hc j) < rho q) (k : Fin N) (hkj : k ≠ j) :
    rho q ≤ dist x (gridCenter hc k) :=
  le_of_not_gt fun hk => hkj (grid_active_unique hc hk hj)

theorem cubeViol_eq_active (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d)
    (j : Fin N) (hx : dist x (gridCenter hc j) < rho q) :
    cubeViol hc A i x = cubeLocal q (A j) (dist x (gridCenter hc j)) i :=
  cubeViol_eq_slot hc A i x j (grid_inactive_other hc hx)

theorem cubeViol_eq_inactive (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d)
    (hx : ∀ j, rho q ≤ dist x (gridCenter hc j)) : cubeViol hc A i x = rho q / 2 := by
  unfold cubeViol
  simp [fun j : Fin N => bump_dist_eq_zero (hx j)]

theorem cubeViol_eq_at_plateau (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ)
    (x : Point d) (j : Fin N) (hx : dist x (gridCenter hc j) ≤ rho q / 2) :
    cubeViol hc A i x = if i ∈ A j then rho q else 0 := by
  rw [cubeViol_eq_active hc A i x j (by linarith [rho_pos q])]
  unfold cubeLocal
  rw [(bump_eq_one_iff (rho_pos q)).mpr (by rwa [abs_of_nonneg dist_nonneg])]
  split_ifs <;> ring

private theorem cubeViol_bounds (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d) :
    0 ≤ cubeViol hc A i x ∧ cubeViol hc A i x ≤ rho q := by
  by_cases hx : ∃ j, dist x (gridCenter hc j) < rho q
  · obtain ⟨j, hj⟩ := hx
    rw [cubeViol_eq_active hc A i x j hj]
    unfold cubeLocal
    have h := bump_nonneg (rho q) (dist x (gridCenter hc j))
    have h' := bump_le_one (rho q) (dist x (gridCenter hc j))
    split_ifs <;> constructor <;> nlinarith [rho_pos q,
      mul_nonneg (rho_pos q).le h, mul_nonneg (rho_pos q).le (sub_nonneg.mpr h')]
  · rw [cubeViol_eq_inactive hc A i x (fun j => le_of_not_gt (fun hj => hx ⟨j, hj⟩))]
    constructor <;> linarith [rho_pos q]

theorem cubeViol_nonneg (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d) :
    0 ≤ cubeViol hc A i x := (cubeViol_bounds hc A i x).1

theorem cubeViol_le_rho (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) (x : Point d) :
    cubeViol hc A i x ≤ rho q := (cubeViol_bounds hc A i x).2

private theorem cubeLocal_lipschitz (D : Labels) (i : ℕ) (r s : ℝ) :
    |cubeLocal q D r i - cubeLocal q D s i| ≤ |r - s| := by
  let c : ℝ := if i ∈ D then 1 else -1
  let p := bump (rho q) r
  let z := bump (rho q) s
  change |rho q / 2 * (1 + c * p) - rho q / 2 * (1 + c * z)| ≤ |r - s|
  have hc : |c| = 1 := by dsimp [c]; split_ifs <;> norm_num
  rw [show rho q / 2 * (1 + c * p) - rho q / 2 * (1 + c * z) =
    rho q / 2 * (c * (p - z)) by ring, abs_mul, abs_mul, hc, one_mul,
    abs_of_pos (div_pos (rho_pos q) (by norm_num))]
  calc
    _ ≤ rho q / 2 * (2 * |r - s| / rho q) :=
      mul_le_mul_of_nonneg_left (bump_lipschitz (rho_pos q) r s)
        (div_nonneg (rho_pos q).le (by norm_num))
    _ = _ := by field_simp [(rho_pos q).ne']

theorem cubeViol_lipschitz (hc : N ≤ q ^ d) (A : Fin N → Labels) (i : ℕ) :
    LipschitzWith 1 (cubeViol hc A i) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have hs (j : Fin N) (hx : ∀ k, k ≠ j → rho q ≤ dist x (gridCenter hc k))
      (hy : ∀ k, k ≠ j → rho q ≤ dist y (gridCenter hc k)) :
      |cubeViol hc A i x - cubeViol hc A i y| ≤ dist x y := by
    rw [cubeViol_eq_slot hc A i x j hx, cubeViol_eq_slot hc A i y j hy]
    exact (cubeLocal_lipschitz _ _ _ _).trans (abs_dist_sub_le x y _)
  by_cases hx : ∃ j, dist x (gridCenter hc j) < rho q
  · obtain ⟨j, hj⟩ := hx
    by_cases hy : ∃ k, dist y (gridCenter hc k) < rho q
    · obtain ⟨k, hk⟩ := hy
      by_cases hjk : j = k
      · subst k
        exact hs j (grid_inactive_other hc hj) (grid_inactive_other hc hk)
      · have hsep := gridCenter_sep hc hjk
        have hdist := grid_centers_le_dist hc j k x y
        have hxy : rho q ≤ dist x y := by linarith [rho_pos q]
        apply le_trans _ hxy
        exact abs_le.mpr ⟨by linarith [cubeViol_nonneg hc A i x, cubeViol_le_rho hc A i y],
          by linarith [cubeViol_le_rho hc A i x, cubeViol_nonneg hc A i y]⟩
    · exact hs j (grid_inactive_other hc hj) (fun k _ => le_of_not_gt (fun hk => hy ⟨k, hk⟩))
  · by_cases hy : ∃ k, dist y (gridCenter hc k) < rho q
    · obtain ⟨k, hk⟩ := hy
      exact hs k (fun j _ => le_of_not_gt (fun hj => hx ⟨j, hj⟩)) (grid_inactive_other hc hk)
    · rw [cubeViol_eq_inactive hc A i x (fun j => le_of_not_gt (fun hj => hx ⟨j, hj⟩)),
        cubeViol_eq_inactive hc A i y (fun k => le_of_not_gt (fun hk => hy ⟨k, hk⟩)),
        sub_self, abs_zero]
      exact dist_nonneg

private theorem cube_sum_sign {U H : Labels} {b : ℕ} (hu : U.card = 2 * b)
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

theorem cubeViol_sum {U : Labels} {b : ℕ} (hc : N ≤ q ^ d) (A : Fin N → Labels)
    (hu : U.card = 2 * b) (hA : ∀ j, A j ∈ U.powersetCard b) (x : Point d) :
    ∑ i ∈ U, cubeViol hc A i x = (U.card : ℝ) * (rho q / 2) := by
  have hsum : (∑ i ∈ U, ∑ j, (if i ∈ A j then (1 : ℝ) else -1) *
      bump (rho q) (dist x (gridCenter hc j))) = 0 := by
    rw [Finset.sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul, cube_sum_sign hu (hA j), zero_mul]
  simp only [cubeViol, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hsum, add_zero, mul_one]
  ring

theorem cubeViol_zero_of_disjoint (hc : N ≤ q ^ d) (A : Fin N → Labels) {S : Labels}
    (j : Fin N) (hd : Disjoint S (A j)) :
    ∃ x ∈ cube d, ∀ i ∈ S, cubeViol hc A i x = 0 := by
  refine ⟨gridCenter hc j, gridCenter_mem_cube hc j, fun i hi => ?_⟩
  rw [cubeViol_eq_at_plateau hc A i _ j (by simpa using (div_nonneg (rho_pos q).le (by norm_num))),
    if_neg (fun ha => Finset.disjoint_left.mp hd hi ha)]

theorem cubeViol_cover_iff (hc : N ≤ q ^ d) (A : Fin N → Labels) (S : Labels) (hN : 0 < N) :
    (∀ j, ¬ Disjoint S (A j)) ↔
      (∀ x ∈ cube d, ∃ i ∈ S, rho q / 2 ≤ cubeViol hc A i x) := by
  constructor
  · intro hs x _
    by_cases hx : ∃ j, dist x (gridCenter hc j) < rho q
    · obtain ⟨j, hj⟩ := hx
      obtain ⟨i, hi, ha⟩ := Finset.not_disjoint_iff.mp (hs j)
      refine ⟨i, hi, ?_⟩
      rw [cubeViol_eq_active hc A i x j hj]
      unfold cubeLocal
      rw [if_pos ha, one_mul]
      have h := bump_nonneg (rho q) (dist x (gridCenter hc j))
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + bump (rho q) (dist x (gridCenter hc j)) by linarith)
          (div_nonneg (rho_pos q).le (by norm_num))
    · obtain ⟨i, hi, _⟩ := Finset.not_disjoint_iff.mp (hs ⟨0, hN⟩)
      exact ⟨i, hi, by rw [cubeViol_eq_inactive hc A i x (fun j => le_of_not_gt (fun hj => hx ⟨j, hj⟩))]⟩
  · intro h j hd
    obtain ⟨x, hx, hz⟩ := cubeViol_zero_of_disjoint hc A j hd
    obtain ⟨i, hi, hbound⟩ := h x hx
    rw [hz i hi] at hbound
    linarith [rho_pos q]

theorem cubeViol_excludes_iff (hc : N ≤ q ^ d) (A : Fin N → Labels) (S : Labels) (hN : 0 < N) :
    (∀ j, ¬ Disjoint S (A j)) ↔ Excludes d (cubeViol hc A) S := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, hbound⟩ := (cubeViol_cover_iff hc A S hN).mp h x hx
    exact ⟨i, hi, (div_pos (rho_pos q) (by norm_num)).trans_le hbound⟩
  · intro h j hd
    obtain ⟨x, hx, hz⟩ := cubeViol_zero_of_disjoint hc A j hd
    obtain ⟨i, hi, hp⟩ := h x hx
    rw [hz i hi] at hp
    exact (lt_irrefl 0) hp

end
end ConstrainedZeta.Hidden
