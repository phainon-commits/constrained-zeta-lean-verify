import Analysis.ContinuousHidden

/-! Finite covering estimate for the universal upper bound in Volume 2B, B4. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden

open scoped BigOperators
noncomputable section

private theorem cast_card_filter {α : Type*} (A : Finset α) (P : α → Prop)
    [DecidablePred P] :
    ((A.filter P).card : ℝ) = ∑ a ∈ A, if P a then 1 else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

private theorem miss_fraction (U : Labels) (v : ℕ → ℝ) {h η : ℝ}
    (hh : 0 < h) (hη : η < 1)
    (hub : ∀ i ∈ U, v i ≤ h)
    (hav : h / 2 * (U.card : ℝ) ≤ ∑ i ∈ U, v i) :
    ((U.filter fun i => v i < η * h).card : ℝ) ≤ (2 * (1 - η))⁻¹ * U.card := by
  classical
  have hs : ∑ i ∈ U, (if v i < η * h then 1 else 0) * (h * (1 - η)) ≤
      ∑ i ∈ U, (h - v i) := by
    apply Finset.sum_le_sum
    intro i hi
    split
    · rename_i hm
      nlinarith
    · simp [sub_nonneg.mpr (hub i hi)]
  rw [← Finset.sum_mul, ← cast_card_filter, Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hp : 0 < 2 * (1 - η) := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hh
  nlinarith only [hs, hav]

private theorem greedy_cover {α : Type*} {U : Labels} (hu : U.Nonempty)
    (A : Finset α) (P : ℕ → α → Prop) {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ x ∈ A, letI := Classical.decPred (fun i => P i x)
      ((U.filter fun i => P i x).card : ℝ) ≤ p * U.card)
    (n : ℕ) (hn : p ^ n * A.card < 1) :
    ∃ S ⊆ U, S.card ≤ n ∧ ∀ x ∈ A, ∃ i ∈ S, ¬ P i x := by
  classical
  let missed (S : Labels) := A.filter fun x => ∀ i ∈ S, P i x
  have hb (m : ℕ) : ∃ S ⊆ U, S.card ≤ m ∧ ((missed S).card : ℝ) ≤ p ^ m * A.card := by
    induction m with
    | zero =>
        exact ⟨∅, Finset.empty_subset U, by simp, by simp [missed]⟩
    | succ m ih =>
        obtain ⟨S,hSU,hm,hS⟩ := ih
        let B := missed S
        have hsum : ∑ i ∈ U, ((B.filter (P i)).card : ℝ) ≤
            ∑ _i ∈ U, p * B.card := by
          simp_rw [cast_card_filter (A := B)]
          rw [Finset.sum_comm]
          calc
            _ = ∑ x ∈ B, ((U.filter fun i => P i x).card : ℝ) := by
              simp_rw [cast_card_filter (A := U)]
            _ ≤ ∑ _x ∈ B, p * U.card := by
              exact Finset.sum_le_sum fun x hx => hf x (Finset.mem_filter.mp hx).1
            _ = _ := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              ring
        obtain ⟨i,hi,hbi⟩ := Finset.exists_le_of_sum_le hu hsum
        have he : missed (insert i S) = B.filter (P i) := by
          ext x
          simp only [B, missed, Finset.mem_filter, Finset.forall_mem_insert]
          tauto
        refine ⟨insert i S, Finset.insert_subset hi hSU,
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hm), ?_⟩
        rw [he, pow_succ']
        calc
          _ ≤ p * B.card := hbi
          _ ≤ p * (p ^ m * A.card) := mul_le_mul_of_nonneg_left hS hp
          _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨S,hSU,hSn,hS⟩ := hb n
  have hc : (missed S).card = 0 := by
    have hz : ((missed S).card : ℝ) < (1 : ℝ) := hS.trans_lt hn
    have hzero : (missed S).card < 1 := by exact_mod_cast hz
    omega
  refine ⟨S,hSU,hSn,fun x hx => ?_⟩
  by_contra h
  have hm : x ∈ missed S := Finset.mem_filter.mpr ⟨hx, fun i hi =>
    by_contra fun hp' => h ⟨i,hi,hp'⟩⟩
  rw [Finset.card_eq_zero.mp hc] at hm
  exact Finset.notMem_empty x hm

private def grid {d q : ℕ} (z : Fin d → Fin (q+1)) : Point d :=
  fun c => ((z c).val : ℝ) / q

private theorem grid_mem {d q : ℕ} (z : Fin d → Fin (q+1)) : grid z ∈ cube d := by
  apply Set.mem_pi.mpr
  intro c _
  have hc : (z c).val ≤ q := by omega
  change 0 ≤ ((z c).val : ℝ) / q ∧ ((z c).val : ℝ) / q ≤ 1
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast hc

private theorem grid_near {d q : ℕ} (hq : 0 < q) {x : Point d} (hx : x ∈ cube d) :
    ∃ z : Fin d → Fin (q+1), dist x (grid z) < 1 / (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let z (c : Fin d) : Fin (q+1) := ⟨⌊x c * q⌋₊, by
    have hs := cube_eval_mem_Icc hx c
    apply (Nat.floor_lt (mul_nonneg hs.1 hqr.le)).mpr
    rw [Nat.cast_add, Nat.cast_one]
    have h := mul_le_mul_of_nonneg_right hs.2 hqr.le
    linarith⟩
  refine ⟨z,(dist_pi_lt_iff (div_pos one_pos hqr)).mpr fun c => ?_⟩
  have hs := cube_eval_mem_Icc hx c
  have hl := Nat.floor_le (mul_nonneg hs.1 hqr.le)
  rw [Real.dist_eq, grid, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hqr).mpr hl))]
  have hu := Nat.lt_floor_add_one (x c * q)
  apply (lt_div_iff₀ hqr).mpr
  rwa [sub_mul, div_mul_cancel₀ _ hqr.ne', sub_lt_iff_lt_add, add_comm]

/-- A grid of (q+1)^d points suffices when its mesh size is below η*h. -/
theorem b4_upper_grid {d q n : ℕ} {h η : ℝ} {U : Labels} {V : ℕ → Point d → ℝ}
    (hq : 0 < q) (hh : 0 < h) (hη : η < 1)
    (hmesh : 1 / (q : ℝ) < η * h)
    (hn : (2 * (1 - η))⁻¹ ^ n * ((q : ℝ) + 1) ^ d < 1)
    (hu : U.Nonempty) (hl : ∀ i ∈ U, LipschitzOnWith 1 (V i) (cube d))
    (hub : ∀ i ∈ U, ∀ x ∈ cube d, V i x ≤ h)
    (hav : ∀ x ∈ cube d, h / 2 * (U.card : ℝ) ≤ ∑ i ∈ U, V i x) :
    ∃ S ⊆ U, S.card ≤ n ∧ Excludes d V S := by
  classical
  let A : Finset (Fin d → Fin (q+1)) := Finset.univ
  have hn' : (2 * (1 - η))⁻¹ ^ n * (A.card : ℝ) < 1 := by
    simpa [A, Fintype.card_fun] using hn
  have hp : 0 ≤ (2 * (1 - η))⁻¹ := inv_nonneg.mpr (by linarith)
  have hf (z : Fin d → Fin (q+1)) (_ : z ∈ A) :=
    miss_fraction U (fun i => V i (grid z)) hh hη
      (fun i hi => hub i hi _ (grid_mem z)) (hav _ (grid_mem z))
  obtain ⟨S,hSU,hSn,hS⟩ := greedy_cover hu A (fun i z => V i (grid z) < η * h) hp hf n hn'
  refine ⟨S,hSU,hSn,fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := grid_near hq hx
  obtain ⟨i,hi,hzi⟩ := hS z (Finset.mem_univ _)
  refine ⟨i,hi,?_⟩
  have hd := (hl i (hSU hi)).dist_le_mul (grid z) (grid_mem z) x hx
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm (grid z) x] at hd
  have hlow := (le_abs_self (V i (grid z) - V i x)).trans hd
  linarith [not_lt.mp hzi]

end
end ConstrainedZeta.Hidden
