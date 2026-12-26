import Analysis.HiddenModel

/-! Cancellation on the hidden coordinates. The number of ways to choose
the required outside labels has a finite difference of one lower degree
by Pascal's identity. No conditional law at a zero-mass layer is needed. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

private theorem split_sum (x : ℕ) (V : Labels) (hx : x ∉ V)
    (F : Labels → ℝ) :
    ∑ A ∈ (insert x V).powerset, F A =
      ∑ A ∈ V.powerset, (F A + F (insert x A)) := by
  have absent : ∀ A ∈ V.powerset, x ∉ A := fun _ h h' => hx (mem_powerset.mp h h')
  have hd : Disjoint V.powerset (V.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro B hB hm
    obtain ⟨A, _, rfl⟩ := mem_image.mp hm
    exact absent _ hB (mem_insert_self _ _)
  have hi : Set.InjOn (insert x) (V.powerset : Set Labels) := by
    intro A hA B hB heq
    have h := congrArg (fun C : Labels => C.erase x) heq
    simpa [absent A hA, absent B hB] using h
  rw [powerset_insert, sum_union hd, sum_image hi, sum_add_distrib]

/-- The alternating sum on d free labels kills the outside factor of order e<d. -/
theorem alternating_choose (V : Labels) (u e : ℕ)
    (hu : V.card ≤ u) (he : e < V.card) :
    ∑ A ∈ V.powerset, (-1 : ℝ)^A.card * ((u-A.card).choose e : ℝ) = 0 := by
  induction V using Finset.induction_on generalizing u e with
  | empty => simp at he
  | @insert x V hx ih =>
    rw [card_insert_of_notMem hx] at hu he
    rw [split_sum x V hx]
    cases e with
    | zero =>
      apply sum_eq_zero
      intro A hA
      have ha : x ∉ A := fun h => hx (mem_powerset.mp hA h)
      simp [card_insert_of_notMem ha, pow_succ]
    | succ e =>
      refine Eq.trans ?_ (ih (u-1) e (by omega) (by omega))
      apply sum_congr rfl
      intro A hA
      have ha : x ∉ A := fun h => hx (mem_powerset.mp hA h)
      have hc := card_le_card (mem_powerset.mp hA)
      rw [card_insert_of_notMem ha, pow_succ,
        show u - (A.card + 1) = u-1-A.card by omega,
        show u - A.card = (u-1-A.card)+1 by omega, Nat.choose_succ_succ']
      push_cast
      ring

/-- Count outside sets containing e specified labels using the complement.
When y<e both counts vanish, including the Nat subtraction boundary. -/
theorem choose_complement_mul {N y e : ℕ} (hy : y ≤ N) (he : e ≤ N) :
    (N-e).choose (N-y) * N.choose e = y.choose e * N.choose y := by
  by_cases h : e ≤ y
  · rw [Nat.choose_symm_of_eq_add (show N-e = (N-y)+(y-e) by omega),
      Nat.mul_comm, ← Nat.choose_mul h, Nat.mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (show N-e < N-y by omega),
      Nat.choose_eq_zero_of_lt (show y < e by omega), zero_mul, zero_mul]

theorem weighted_layer {b r j e : ℕ} (hr : r ≤ b) (hj : j ≤ b)
    (he : e ≤ 2*b-r) :
    (((2*b-r-e).choose (2*b-r-(b-j)) : ℕ) : ℝ) * correction b r j =
      (-1 : ℝ)^j * ((b-j).choose e : ℝ) *
        (((2*b-r).choose b : ℝ) / ((2*b-r).choose e : ℝ)) := by
  have hy : b-j ≤ 2*b-r := by omega
  have ny : ((2*b-r).choose (b-j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hy).ne'
  have ne : ((2*b-r).choose e : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos he).ne'
  have h := congrArg (Nat.cast : ℕ → ℝ) (choose_complement_mul hy he)
  push_cast at h
  unfold correction
  field_simp
  have hmul := congrArg (fun x : ℝ => ((2*b-r).choose b : ℝ) * x) h
  linarith only [hmul]


/-- After conditioning on positive tests in R, the e outside tests
leave strictly more than e freely variable hidden labels. -/
theorem sliced_correction_zero (V : Labels) (b r a e : ℕ)
    (hr : r ≤ b) (hv : a + V.card = r) (he : e < V.card) :
    ∑ A ∈ V.powerset, (((2*b-r-e).choose (2*b-r-(b-(a+A.card))) : ℕ) : ℝ)
      * correction b r (a+A.card) = 0 := by
  have h := alternating_choose V (b-a) e (by omega) he
  let c := (-1 : ℝ)^a * (((2*b-r).choose b : ℝ) / ((2*b-r).choose e : ℝ))
  refine Eq.trans ?_ (show c * (∑ A ∈ V.powerset,
      (-1 : ℝ)^A.card * ((b-a-A.card).choose e : ℝ)) = 0 by rw [h, mul_zero])
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro A hm
  have ha := card_le_card (mem_powerset.mp hm)
  rw [weighted_layer hr (by omega) (by omega), pow_add, Nat.sub_add_eq]
  dsimp [c]
  ring

end
end ConstrainedZeta.Hidden
