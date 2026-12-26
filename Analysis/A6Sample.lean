import Analysis.AverageJet
import Analysis.EndpointLayer

/-! Volume II A §4. Shared constraint choices and completion at the remaining net points. -/
set_option autoImplicit false

namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
open scoped BigOperators

private theorem exists_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {f : Ω → ℝ} (hi : Integrable f π)
    {K : ℝ} (hK : (∫ x, f x ∂π) ≤ K) : ∃ x, f x ≤ K := by
  by_contra! h
  let g := fun x => f x - K
  have hg (x) : 0 < g x := sub_pos.mpr (h x)
  have hs : Function.support g = univ :=
    Set.eq_univ_of_forall fun x => (hg x).ne'
  have hint : Integrable g π := hi.sub (integrable_const K)
  have hpos : 0 < ∫ x, g x ∂π :=
    (integral_pos_iff_support_of_nonneg (fun x => (hg x).le) hint).mpr
      (by rw [hs, measure_univ]; exact zero_lt_one)
  change 0 < ∫ x, f x - K ∂π at hpos
  rw [integral_sub hi (integrable_const K), integral_const, probReal_univ, one_smul] at hpos
  exact hK.not_gt (sub_pos.mp hpos)

private theorem choose_next {Ω ι : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (S : ι → Set Ω) (q : ι → ℝ)
    (hS : ∀ i, NullMeasurableSet (S i) π) (hp : ∀ i, q i ≤ π.real (S i))
    (n : ℕ) (F : Finset ι) :
    ∃ a, (∑ i ∈ F, (S i)ᶜ.indicator (fun _ => Real.exp (-(n : ℝ) * q i)) a) ≤
      ∑ i ∈ F, Real.exp (-((n + 1 : ℕ) : ℝ) * q i) := by
  let g : ι → Ω → ℝ := fun i => (S i)ᶜ.indicator (fun _ => Real.exp (-(n : ℝ) * q i))
  have hg (i : ι) : Integrable (g i) π :=
    (integrable_const _).indicator₀ (hS i).compl
  refine exists_le_of_integral_le π (integrable_finsetSum F (fun i _ => hg i)) ?_
  rw [integral_finsetSum F (fun i _ => hg i)]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [g]
  rw [integral_indicator₀ (hS i).compl, setIntegral_const, smul_eq_mul, measureReal_compl₀ (hS i),
    probReal_univ]
  calc
    _ ≤ Real.exp (-q i) * Real.exp (-(n : ℝ) * q i) :=
      mul_le_mul_of_nonneg_right (by linarith [hp i, Real.add_one_le_exp (-q i)])
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring

private theorem choose_or_miss {Ω ι : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (S : ι → Set Ω) (q : ι → ℝ)
    (hS : ∀ i, NullMeasurableSet (S i) π) (hp : ∀ i, q i ≤ π.real (S i))
    (n : ℕ) (F : Finset ι) :
    ∃ (T : Finset Ω) (R : Finset ι), T.card ≤ n ∧
      (R.card : ℝ) ≤ ∑ i ∈ F, Real.exp (-(n : ℝ) * q i) ∧
      ∀ i ∈ F, i ∉ R → ∃ a ∈ T, a ∈ S i := by
  classical
  induction n generalizing F with
  | zero =>
    exact ⟨∅, F, by simp, by simp, fun _ hi h => (h hi).elim⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := choose_next π S q hS hp n F
    let F' := F.filter (fun i => a ∉ S i)
    have hweight : (∑ i ∈ F', Real.exp (-(n : ℝ) * q i)) ≤
        ∑ i ∈ F, Real.exp (-((n + 1 : ℕ) : ℝ) * q i) := by
      calc
        _ = ∑ i ∈ F, (S i)ᶜ.indicator (fun _ => Real.exp (-(n : ℝ) * q i)) a := by
          rw [show F' = F.filter (fun i => a ∉ S i) by rfl, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : a ∈ S i <;> simp [Set.indicator, h]
        _ ≤ _ := ha
    obtain ⟨T, R, hT, hR, hcover⟩ := ih F'
    refine ⟨insert a T, R, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT),
      hR.trans hweight, ?_⟩
    intro i hi hiR
    by_cases his : a ∈ S i
    · exact ⟨a, Finset.mem_insert_self _ _, his⟩
    · obtain ⟨b, hb, hs⟩ := hcover i (Finset.mem_filter.mpr ⟨hi, his⟩) hiR
      exact ⟨b, Finset.mem_insert_of_mem hb, hs⟩

/-- Shared choices leave at most the exponential bound on missed net points.
One additional constraint for each missed point completes the finite certificate. -/
theorem shared_sample {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (π : Measure Ω) [IsProbabilityMeasure π] (S : ι → Set Ω) (q : ι → ℝ)
    (hS : ∀ i, NullMeasurableSet (S i) π) (hq : ∀ i, 0 < q i)
    (hp : ∀ i, q i ≤ π.real (S i)) (n : ℕ) :
    ∃ T : Finset Ω, (T.card : ℝ) ≤ n + ∑ i, Real.exp (-(n : ℝ) * q i) ∧
      ∀ i, ∃ a ∈ T, a ∈ S i := by
  classical
  obtain ⟨T, R, hT, hR, hcover⟩ := choose_or_miss π S q hS hp n Finset.univ
  have hne (i : ι) : ∃ a, a ∈ S i :=
    nonempty_of_measureReal_ne_zero ((hq i).trans_le (hp i)).ne'
  choose a ha using hne
  refine ⟨T ∪ R.image a, ?_, ?_⟩
  · have hI : (R.image a).card ≤ R.card := Finset.card_image_le
    have hC : (T ∪ R.image a).card ≤ T.card + R.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hI _)
    calc
      _ ≤ (T.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hC
      _ ≤ _ := add_le_add (by exact_mod_cast hT) hR
  · intro i
    by_cases hi : i ∈ R
    · exact ⟨a i, Finset.mem_union_right _ (Finset.mem_image_of_mem a hi), ha i⟩
    · obtain ⟨b, hb, hs⟩ := hcover i (Finset.mem_univ _) hi
      exact ⟨b, Finset.mem_union_left _ hb, hs⟩

end ConstrainedZeta.Hidden.Endpoint

