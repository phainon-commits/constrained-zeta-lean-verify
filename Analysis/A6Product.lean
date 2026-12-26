import Analysis.A7Cube

/-! Volume II A §4. Product partitions and Lipschitz bounds for the A6 examples. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint

open Finset

/-- A partition of unity in one coordinate gives a product partition on the cube. -/
theorem product_sum {n d : ℕ} (φ : Fin (n + 1) → ℝ → ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i, φ i t = 1) (x : UnitCube d) :
    ∑ j : Fin d → Fin (n + 1), ∏ k : Fin d, φ (j k) (x.val k) = 1 := calc
  _ = ∏ k : Fin d, ∑ i, φ i (x.val k) :=
    (Fintype.prod_sum (fun k i => φ i (x.val k))).symm
  _ = ∏ _ : Fin d, (1 : ℝ) :=
    prod_congr rfl fun k _ => h (x.val k) (cube_eval_mem_Icc x.property k)
  _ = 1 := by simp

private theorem abs_prod_difference_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) {D : ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ i, |a i - b i| ≤ D) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    have hprod : |∏ k ∈ s, a k| ≤ 1 := by
      rw [abs_of_nonneg (prod_nonneg fun k _ => (ha k).1)]
      exact prod_le_one (fun k _ => (ha k).1) (fun k _ => (ha k).2)
    have hbi : |b i| ≤ 1 := by
      rw [abs_of_nonneg (hb i).1]
      exact (hb i).2
    calc
      _ = |(a i - b i) * (∏ k ∈ s, a k) + b i * ((∏ k ∈ s, a k) - ∏ k ∈ s, b k)| := by
        congr 1
        ring
      _ ≤ |(a i - b i) * (∏ k ∈ s, a k)| + |b i * ((∏ k ∈ s, a k) - ∏ k ∈ s, b k)| :=
        abs_add_le _ _
      _ ≤ D + (s.card : ℝ) * D := by
        rw [abs_mul, abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hprod).trans (hD i))
          ((mul_le_of_le_one_left (abs_nonneg _) hbi).trans ih)
      _ = _ := by ring

/-- Scaling the product by 1/n cancels the Lipschitz constant of each factor. -/
theorem scaled_product_lip {n d : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (hn : 0 < n)
    (hu : ∀ i t, φ i t ∈ Set.Icc (0 : ℝ) 1) (hl : ∀ i, LipschitzWith (n : NNReal) (φ i))
    (j : Fin d → Fin (n + 1)) :
    LipschitzWith (d : NNReal) (fun x : UnitCube d =>
      (1 / (n : ℝ)) * ∏ k : Fin d, φ (j k) (x.val k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hk (k : Fin d) :
      |φ (j k) (x.val k) - φ (j k) (y.val k)| ≤ (n : ℝ) * dist x y := by
    calc
      _ = dist (φ (j k) (x.val k)) (φ (j k) (y.val k)) := (Real.dist_eq _ _).symm
      _ ≤ (n : ℝ) * dist (x.val k) (y.val k) := by
        simpa only [NNReal.coe_natCast] using (hl (j k)).dist_le_mul (x.val k) (y.val k)
      _ ≤ _ := mul_le_mul_of_nonneg_left (dist_le_pi_dist x.val y.val k) (by positivity)
  have hdiff := abs_prod_difference_le univ (fun k => φ (j k) (x.val k))
    (fun k => φ (j k) (y.val k)) (fun k => hu _ _) (fun k => hu _ _) hk
  rw [Real.dist_eq]
  simp only [NNReal.coe_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ (1 / (n : ℝ)) by positivity)]
  simp only [card_univ, Fintype.card_fin] at hdiff
  calc
    _ ≤ (1 / (n : ℝ)) * ((d : ℝ) * ((n : ℝ) * dist x y)) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = _ := by field_simp

end ConstrainedZeta.Hidden.Endpoint
