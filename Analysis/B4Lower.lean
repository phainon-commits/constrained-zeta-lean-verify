import Analysis.HiddenModel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Pi

/-! Volume 2B §2. A polynomial-size sample of half-sets evades every sufficiently short
candidate certificate. The probability argument is expressed by finite cardinalities. -/

set_option autoImplicit false

namespace ConstrainedZeta.Hidden
open Finset
noncomputable section

private theorem choose_miss_ratio {b n : ℕ} (hb : 0 < b) (hn : 4 * n^2 ≤ b) :
    1 / (2 * (2 : ℝ)^n) ≤ ((2 * b - n).choose b : ℝ) / ((2 * b).choose b : ℝ) := by
  have hn_sq : n ≤ n^2 := by
    by_cases h : n = 0
    · simp [h]
    · calc
        n = n * 1 := by simp
        _ ≤ n * n := Nat.mul_le_mul_left _ (by omega)
        _ = n^2 := by rw [pow_two]
  have hnb : n ≤ b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hM : (0 : ℝ) < ((2 * b).choose b : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hD : (0 : ℝ) < ((2 * b).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsym : 2 * b - n - b = b - n := by omega
  have he := Nat.choose_mul (n := 2 * b) hnb
  rw [← hsym, Nat.choose_symm (by omega : b ≤ 2 * b - n)] at he
  have he' : ((2 * b).choose b : ℝ) * (b.choose n : ℝ) =
      ((2 * b).choose n : ℝ) * ((2 * b - n).choose b : ℝ) := by exact_mod_cast he
  have heq : ((2 * b - n).choose b : ℝ) / ((2 * b).choose b : ℝ) =
      (b.choose n : ℝ) / ((2 * b).choose n : ℝ) := by
    apply (div_eq_div_iff hM.ne' hD.ne').2
    linarith [he']
  have hfrac : (n : ℝ) / b ≤ 1 := by
    have hnb' : (n : ℝ) ≤ b := by exact_mod_cast hnb
    exact (div_le_one hb').2 hnb'
  have hquad : ((n : ℝ)^2) * 4 ≤ b := by
    exact_mod_cast (show n^2 * 4 ≤ b by omega)
  have hquarter : (n : ℝ)^2 / b ≤ 1 / 4 := by
    apply (div_le_iff₀ hb').2
    linarith
  have hbern := one_add_mul_le_pow (a := -(n : ℝ) / b)
    (show (-2 : ℝ) ≤ -(n : ℝ) / b by rw [neg_div]; linarith) n
  rw [neg_div, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg,
    ← mul_div_assoc, ← pow_two] at hbern
  have hhalf : (1 : ℝ) / 2 ≤ (1 - (n : ℝ) / b)^n := by linarith
  have hstep : (1 : ℝ) / (2 * (2 : ℝ)^n) ≤ (((b - n : ℕ) : ℝ) / (2 * b))^n := by
    rw [Nat.cast_sub hnb, show ((b : ℝ) - n) / (2 * b) =
        (1 - (n : ℝ) / b) / 2 by field_simp, div_pow, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hhalf (by positivity)
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hupp : ((2 * b).choose n : ℝ) ≤ (2 * (b : ℝ))^n / n.factorial := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.choose_le_pow_div (α := ℝ) n (2 * b))
  have hlow : (((b - n : ℕ) : ℝ)^n) / n.factorial ≤ (b.choose n : ℝ) := by
    apply le_trans _ (Nat.pow_le_choose (α := ℝ) n b)
    gcongr
    omega
  rw [heq]
  refine hstep.trans ?_
  rw [div_pow]
  calc
    (((b - n : ℕ) : ℝ)^n) / (2 * (b : ℝ))^n =
        ((((b - n : ℕ) : ℝ)^n) / n.factorial) / ((2 * (b : ℝ))^n / n.factorial) := by
          field_simp
    _ ≤ (b.choose n : ℝ) / ((2 * b).choose n : ℝ) :=
      div_le_div₀ (by positivity) hlow hD hupp

private theorem card_disjoint_blocks {U S : Labels} {b : ℕ} (hS : S ⊆ U) :
    ((U.powersetCard b).filter fun H => Disjoint S H).card = (U.card - S.card).choose b := by
  have h : ((U.powersetCard b).filter fun H => Disjoint S H) = (U \ S).powersetCard b := by
    ext H
    simp [Finset.subset_sdiff, disjoint_comm, and_left_comm, and_comm]
  rw [h, Finset.card_powersetCard, Finset.card_sdiff_of_subset hS]

/-- If the finite union bound is strict, one sample has a block disjoint from each
candidate of size at most n. Repetitions among the sampled blocks are allowed. -/
theorem many_misses {U : Labels} {b n N : ℕ}
    (hu : U.card = 2 * b) (hb : 0 < b) (hn : 4 * n^2 ≤ b)
    (hprob : ((2 * b : ℕ) : ℝ)^n < Real.exp ((N : ℝ) / (2 * 2^n))) :
    ∃ H : Fin N → Labels, (∀ j, H j ∈ U.powersetCard b) ∧
      ∀ S ⊆ U, S.card ≤ n → ∃ j, Disjoint S (H j) := by
  classical
  let D := U.powersetCard b
  let M := (2 * b).choose b
  let L := (2 * b - n).choose b
  let bad (S : Labels) : Finset (Fin N → ↥D) :=
    univ.filter fun H => ∀ j, ¬ Disjoint S (H j : Labels)
  let badUnion := (U.powersetCard n).biUnion bad
  have hD : D.card = M := by simp [D, M, hu]
  have hbad (S : Labels) (hS : S ∈ U.powersetCard n) : (bad S).card ≤ (M - L)^N := by
    let T := D.filter fun H => ¬ Disjoint S H
    have hTc : T.card = M - L := by
      have hSmem := mem_powersetCard.mp hS
      have hhit : T = D \ D.filter (fun H => Disjoint S H) := by
        ext H
        simp [T]
        tauto
      rw [hhit, card_sdiff_of_subset (filter_subset _ _), hD]
      rw [show (D.filter (fun H => Disjoint S H)).card = L by
        simp only [D, L, card_disjoint_blocks hSmem.1, hSmem.2, hu]]
    let f : ↥(bad S) → Fin N → ↥T := fun H j =>
      ⟨(H.1 j).1, mem_filter.mpr ⟨(H.1 j).2, (mem_filter.mp H.2).2 j⟩⟩
    have hf : Function.Injective f := by
      intro H H' heq
      apply Subtype.ext
      funext j
      apply Subtype.ext
      exact congrArg (fun g : Fin N → ↥T => (g j).1) heq
    simpa [Fintype.card_fun, hTc] using Fintype.card_le_of_injective f hf
  have hbadUnion : badUnion.card ≤ (2*b)^n * (M - L)^N := by
    calc
      _ ≤ (U.powersetCard n).card * (M - L)^N := card_biUnion_le_card_mul _ _ _ hbad
      _ ≤ (2*b)^n * (M - L)^N := by
        rw [card_powersetCard, hu]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hLM : L ≤ M := Nat.choose_mono b (Nat.sub_le _ _)
  have hp := choose_miss_ratio hb hn
  change (1 : ℝ) / (2 * 2^n) ≤ (L : ℝ) / M at hp
  let x : ℝ := (N : ℝ) / (2 * 2^n)
  have he : (1 - (L : ℝ) / M)^N ≤ Real.exp (-x) := by
    have hh : 0 ≤ 1 - (L : ℝ) / M :=
      sub_nonneg.mpr ((div_le_one hM).2 (by exact_mod_cast hLM))
    calc
      _ ≤ Real.exp (-(L : ℝ) / M)^N :=
        pow_le_pow_left₀ hh (by simpa only [neg_div] using Real.one_sub_le_exp_neg ((L : ℝ) / M)) _
      _ = Real.exp ((N : ℝ) * (-(L : ℝ) / M)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-x) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ N by positivity)
        rw [neg_div, mul_neg]
        simpa only [← mul_div_assoc, mul_one, x, neg_le_neg_iff] using h
  have hLt : (2*b)^n * (M - L)^N < M^N := by
    have hpow : (0 : ℝ) < (M : ℝ)^N := pow_pos hM _
    have hmul : (((2*b : ℕ) : ℝ)^n) * Real.exp (-x) < 1 := by
      calc
        _ < Real.exp x * Real.exp (-x) := mul_lt_mul_of_pos_right hprob (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfac : ((M : ℝ) - L)^N = (M : ℝ)^N * (1 - (L : ℝ) / M)^N := by
      rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hM.ne']
    suffices h : ((2*b : ℕ) : ℝ)^n * ((M : ℝ) - L)^N < (M : ℝ)^N by
      exact_mod_cast (show (((2*b)^n * (M - L)^N : ℕ) : ℝ) < ((M^N : ℕ) : ℝ) by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hLM] using h)
    rw [hfac]
    calc
      _ = (M : ℝ)^N * (((2*b : ℕ) : ℝ)^n * (1 - (L : ℝ) / M)^N) := by ring
      _ ≤ (M : ℝ)^N * (((2*b : ℕ) : ℝ)^n * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hpow.le
      _ < (M : ℝ)^N * 1 := mul_lt_mul_of_pos_left hmul hpow
      _ = _ := mul_one _
  have huniv : (univ : Finset (Fin N → ↥D)).card = M^N := by
    simp [hD]
  have hnot : ¬ (univ : Finset (Fin N → ↥D)) ⊆ badUnion := by
    intro h
    have hc := card_le_card h
    rw [huniv] at hc
    exact (not_lt_of_ge (hc.trans hbadUnion)) hLt
  obtain ⟨H, _, hH⟩ := not_subset.mp hnot
  refine ⟨fun j => (H j).1, fun j => (H j).2, ?_⟩
  intro S hSU hSn
  have hnU : n ≤ U.card := by
    rw [hu]
    have hh : n ≤ n^2 := by
      by_cases hn0 : n = 0
      · simp [hn0]
      · simpa only [pow_two, Nat.mul_one] using (Nat.mul_le_mul_left n (show 1 ≤ n by omega))
    omega
  obtain ⟨S', hSS', hS'U, hS'n⟩ := exists_subsuperset_card_eq hSU hSn hnU
  have hS'mem : S' ∈ U.powersetCard n := mem_powersetCard.mpr ⟨hS'U, hS'n⟩
  by_contra! hmiss
  exact hH (mem_biUnion.mpr ⟨S', hS'mem, mem_filter.mpr ⟨mem_univ _, fun j hd =>
    hmiss j (hd.mono_left hSS')⟩⟩)

end
end ConstrainedZeta.Hidden
