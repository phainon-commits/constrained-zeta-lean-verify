import Analysis.A5Nodes

/-! Volume II A §2.3. Signed interpolation weights for the power-law endpoint
density. The two positive parts agree in moments after the missing baseline
is added to the odd part. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Polynomial Finset
noncomputable section
variable {k d : ℕ} {δ B L : ℝ}

/-- Integral of the j-th basis function against the baseline on [0,δ]. -/
def lowerWeight (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) : ℝ :=
  ∫ x in (0:ℝ)..δ, density d L x * gridBasis (lobatto k δ B) j x

def lowerPlus (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) : ℝ :=
  if Even j.val then lowerWeight k d L δ B j else 0

def lowerMinus (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) : ℝ :=
  if Even j.val then 0 else -lowerWeight k d L δ B j

theorem lowerWeight_integrable (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) :
    IntervalIntegrable (fun x => density d L x * gridBasis (lobatto k δ B) j x)
      volume 0 δ := by
  apply Continuous.intervalIntegrable
  unfold density gridBasis
  fun_prop

theorem lowerWeight_sign (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (d : ℕ) (j : Fin (k+1)) : 0 ≤ (-1:ℝ)^j.val * lowerWeight k d L δ B j := by
  rw [lowerWeight, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_nonneg hδ
  intro x hx
  have h := hx.1
  rw [mul_left_comm]
  exact mul_nonneg (by unfold density; positivity) (lobatto_sign hk hB j hx.2)

theorem lowerPlus_nonneg (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (d : ℕ) (j : Fin (k+1)) : 0 ≤ lowerPlus k d L δ B j := by
  unfold lowerPlus
  split
  · rename_i he
    simpa only [he.neg_one_pow, one_mul] using lowerWeight_sign hk hδ hB hL d j
  · exact le_rfl

theorem lowerMinus_nonneg (hk : 0 < k) (hδ : 0 ≤ δ) (hB : δ < B) (hL : 0 < L)
    (d : ℕ) (j : Fin (k+1)) : 0 ≤ lowerMinus k d L δ B j := by
  unfold lowerMinus
  split
  · exact le_rfl
  · rename_i he
    have ho := Nat.not_even_iff_odd.mp he
    simpa only [ho.neg_one_pow, neg_one_mul] using lowerWeight_sign hk hδ hB hL d j

theorem lowerPlus_le_abs (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) :
    lowerPlus k d L δ B j ≤ |lowerWeight k d L δ B j| := by
  unfold lowerPlus
  split
  · exact le_abs_self _
  · exact abs_nonneg _

theorem lowerMinus_le_abs (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) :
    lowerMinus k d L δ B j ≤ |lowerWeight k d L δ B j| := by
  unfold lowerMinus
  split
  · exact abs_nonneg _
  · exact neg_le_abs _

theorem lowerPlus_zero (k d : ℕ) (L δ B : ℝ) :
    lowerPlus k d L δ B 0 = lowerWeight k d L δ B 0 := by
  simp [lowerPlus]

theorem lowerWeight_split (k d : ℕ) (L δ B : ℝ) (j : Fin (k+1)) :
    lowerWeight k d L δ B j = lowerPlus k d L δ B j - lowerMinus k d L δ B j := by
  unfold lowerPlus lowerMinus
  split <;> simp

/-- Exact weighted quadrature for polynomials through degree k. -/
theorem lowerWeight_eval (hk : 0 < k) (hB : δ < B) (d : ℕ) (L : ℝ)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) :
    ∑ j, lowerWeight k d L δ B j * P.eval (lobatto k δ B j) =
      ∫ x in (0:ℝ)..δ, density d L x * P.eval x := by
  let v := lobatto k δ B
  have hs (j : Fin (k+1)) (_ : j ∈ univ) :=
    (lowerWeight_integrable k d L δ B j).const_mul (P.eval (v j))
  calc
    _ = ∑ j, ∫ x in (0:ℝ)..δ,
          P.eval (v j) * (density d L x * gridBasis (lobatto k δ B) j x) := by
      apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul, lowerWeight, mul_comm]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum hs]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [← lobatto_interpolate hk hB P hP x, Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      exact mul_left_comm _ _ _

theorem lowerWeight_moment (hk : 0 < k) (hB : δ < B) (d : ℕ) (L : ℝ)
    (i : ℕ) (hi : i ≤ k) :
    ∑ j, lowerWeight k d L δ B j * (lobatto k δ B j)^i =
      ∫ x in (0:ℝ)..δ, density d L x * x^i := by
  simpa only [eval_pow, eval_X] using
    lowerWeight_eval hk hB d L (X^i) (by simpa only [natDegree_X_pow] using hi)

/-- The two nonnegative parts match moments after restoring the baseline. -/
theorem lower_moments (hk : 0 < k) (hB : δ < B) (d : ℕ) (L : ℝ)
    (i : ℕ) (hi : i ≤ k) :
    (∫ x in (0:ℝ)..δ, density d L x * x^i) +
      (∑ j, lowerMinus k d L δ B j * (lobatto k δ B j)^i) =
      ∑ j, lowerPlus k d L δ B j * (lobatto k δ B j)^i := by
  rw [← lowerWeight_moment hk hB d L i hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [lowerWeight_split, sub_mul, sub_add_cancel]

theorem lowerPlus_mass (hk : 0 < k) (hB : δ < B) (d : ℕ) (L : ℝ) :
    ∑ j, lowerPlus k d L δ B j = model k 0 d L δ B := by
  have h := lowerWeight_eval hk hB d L (endpointPolynomial k δ B)
    (natDegree_endpointPolynomial k δ B)
  simpa only [eval_endpointPolynomial, endpoint_lobatto hk hB, mul_ite, mul_one, mul_zero,
    lowerPlus, model, pow_zero, mul_comm (density d L _)] using h

theorem lowerMinus_mass (hk : 0 < k) (hd : 0 < d) (hL : 0 < L) (hδ : 0 < δ) (hB : δ < B) :
    ∑ j, lowerMinus k d L δ B j = model k 0 d L δ B - (δ/L)^d := by
  have hρ : (∫ x in (0:ℝ)..δ, density d L x) = (δ/L)^d := by
    simpa [density] using beta_monomial hd hL hδ 0
  have h := lower_moments hk hB d L 0 (Nat.zero_le _)
  simp only [pow_zero, mul_one, hρ, lowerPlus_mass hk hB] at h
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

end
end ConstrainedZeta.Hidden.Endpoint
