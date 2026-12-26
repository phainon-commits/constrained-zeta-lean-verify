import Analysis.B5Atoms

/-! Symmetric designs furnish the order-two equality examples in Volume II, B5. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset
noncomputable section

/-- A simple symmetric two-design, with fixed block size and replication number K. -/
structure SymmetricTwoDesign (B : Labels) (D : Finset Labels) (K lam : ℕ) : Prop where
  block_subset : ∀ H ∈ D, H ⊆ B
  block_card : ∀ H ∈ D, H.card = K
  symmetric : D.card = B.card
  points : ∀ i ∈ B, (D.filter fun H => i ∈ H).card = K
  pairs : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (D.filter fun H => i ∈ H ∧ j ∈ H).card = lam
  positive_index : 0 < lam
  index_lt : lam < K
  block_lt : K < B.card

variable {B : Labels} {D : Finset Labels} {K lam : ℕ}

private theorem SymmetricTwoDesign.balance (hd : SymmetricTwoDesign B D K lam) :
    (B.card - 1) * lam = K * (K - 1) := by
  have hv := hd.block_lt
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < B.card by omega)
  calc
    (B.card - 1) * lam = ∑ j ∈ B.erase i, (D.filter fun H => i ∈ H ∧ j ∈ H).card := by
      rw [sum_const_nat (fun j hj => hd.pairs i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm),
        card_erase_of_mem hi]
    _ = ∑ j ∈ B.erase i, ∑ H ∈ D.filter (fun H => i ∈ H), if j ∈ H then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, filter_filter]
      simp [sum_const]
    _ = ∑ H ∈ D.filter (fun H => i ∈ H), ∑ j ∈ B.erase i, if j ∈ H then (1 : ℕ) else 0 :=
      sum_comm
    _ = K * (K - 1) := by
      rw [sum_const_nat, hd.points i hi]
      intro H hH
      obtain ⟨hD, hiH⟩ := mem_filter.mp hH
      have hf : (B.erase i).filter (fun j => j ∈ H) = H.erase i := by
        ext j
        simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hd.block_subset H hD h.2⟩, h.2⟩⟩
      rw [← sum_filter, hf]
      simp [sum_const, card_erase_of_mem hiH, hd.block_card H hD]

def designTotal (B : Labels) (K : ℕ) : ℝ :=
  (B.card : ℝ) + ((B.card : ℝ) - K) * ((K : ℝ) - 1)

def designNu (B : Labels) (K lam : ℕ) : Law := fun H =>
  ((if H ∈ singles B then (K : ℝ) - lam else 0) +
    (if H = B then (lam : ℝ) else 0)) / designTotal B K

def designMu (B : Labels) (D : Finset Labels) (K : ℕ) : Law := fun H =>
  ((if H ∈ D then (1 : ℝ) else 0) +
    (if H = ∅ then ((B.card : ℝ) - K) * ((K : ℝ) - 1) else 0)) / designTotal B K

private def designMoment (B : Labels) (p : Law) (I : Labels) : ℝ :=
  ∑ H ∈ B.powerset, if I ⊆ H then p H else 0

private theorem designMoment_add_div (B : Labels) (p q : Law) (d : ℝ) (I : Labels) :
    designMoment B (fun H => (p H + q H) / d) I =
      (designMoment B p I + designMoment B q I) / d := by
  unfold designMoment
  rw [← sum_add_distrib, Finset.sum_div]
  apply sum_congr rfl
  intro H _
  by_cases h : I ⊆ H <;> simp [h]

private theorem designMoment_family (B I : Labels) (A : Finset Labels)
    (hA : A ⊆ B.powerset) (w : ℝ) :
    designMoment B (fun H => if H ∈ A then w else 0) I =
      ((A.filter fun H => I ⊆ H).card : ℝ) * w := by
  unfold designMoment
  rw [← sum_subset hA]
  · trans ∑ H ∈ A.filter (fun H => I ⊆ H), w
    · rw [sum_filter]
      apply sum_congr rfl
      intro H hH
      simp [hH]
    · simp [sum_const, nsmul_eq_mul]
  · intro H _ hn
    simp [hn]

private theorem designMoment_point_mass (B I T : Labels) (hT : T ⊆ B) (w : ℝ) :
    designMoment B (fun H => if H = T then w else 0) I = if I ⊆ T then w else 0 := by
  unfold designMoment
  rw [sum_eq_single_of_mem T (mem_powerset.mpr hT)]
  · simp
  · intro H _ hn
    simp [hn]

private theorem singletonCard (B : Labels) : (singles B).card = B.card :=
  card_image_of_injective _ (fun _ _ h => singleton_inj.mp h)

private theorem mem_singles (B H : Labels) : H ∈ singles B ↔ ∃ i ∈ B, H = {i} := by
  simp only [singles, mem_image, eq_comm]

private theorem singles_subset_powerset (B : Labels) : singles B ⊆ B.powerset := by
  intro H hH
  obtain ⟨i, hi, rfl⟩ := (mem_singles B H).mp hH
  exact mem_powerset.mpr (singleton_subset_iff.mpr hi)

private theorem filter_singles_single (B : Labels) {i : ℕ} (hi : i ∈ B) :
    ((singles B).filter fun H => ({i} : Labels) ⊆ H) = {{i}} := by
  ext H
  simp only [mem_filter, singleton_subset_iff, mem_singleton]
  constructor
  · rintro ⟨hH, hmem⟩
    obtain ⟨j, _, rfl⟩ := (mem_singles B H).mp hH
    rw [mem_singleton.mp hmem]
  · rintro rfl
    exact ⟨(mem_singles B {i}).mpr ⟨i, hi, rfl⟩, mem_singleton_self i⟩

private theorem filter_singles_pair (B : Labels) {i j : ℕ} (hne : i ≠ j) :
    ((singles B).filter fun H => ({i,j} : Labels) ⊆ H) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro H hH
  obtain ⟨hS, hsub⟩ := mem_filter.mp hH
  obtain ⟨a, _, rfl⟩ := (mem_singles B H).mp hS
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simpa only [mem_singleton] using hne), card_singleton, card_singleton] at hcard
  omega

private theorem SymmetricTwoDesign.parameters (hd : SymmetricTwoDesign B D K lam) :
    1 < (K : ℝ) ∧ (K : ℝ) < B.card ∧ 0 < (lam : ℝ) ∧ (lam : ℝ) < K := by
  exact ⟨by exact_mod_cast (show 1 < K by have := hd.positive_index; have := hd.index_lt; omega),
    by exact_mod_cast hd.block_lt, by exact_mod_cast hd.positive_index,
    by exact_mod_cast hd.index_lt⟩

private theorem SymmetricTwoDesign.total_pos (hd : SymmetricTwoDesign B D K lam) :
    0 < designTotal B K := by
  obtain ⟨hK, hv, _, _⟩ := hd.parameters
  unfold designTotal
  nlinarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hK)]

private theorem SymmetricTwoDesign.total_eq (hd : SymmetricTwoDesign B D K lam) :
    (B.card : ℝ) * ((K : ℝ) - lam) + lam = designTotal B K := by
  have hK : 1 ≤ K := by have := hd.index_lt; omega
  have hv : 1 ≤ B.card := by have := hd.block_lt; omega
  have hbalance := congrArg (fun n : ℕ => (n : ℝ)) hd.balance
  push_cast [Nat.cast_sub hK, Nat.cast_sub hv] at hbalance
  unfold designTotal
  nlinarith

private theorem SymmetricTwoDesign.nu_moment (_hd : SymmetricTwoDesign B D K lam) (I : Labels) :
    designMoment B (designNu B K lam) I =
      (((singles B).filter fun H => I ⊆ H).card * ((K : ℝ) - lam) +
        (if I ⊆ B then (lam : ℝ) else 0)) / designTotal B K := by
  unfold designNu
  rw [designMoment_add_div, designMoment_family _ _ _ (singles_subset_powerset B),
    designMoment_point_mass _ _ _ Subset.rfl]

private theorem SymmetricTwoDesign.mu_moment (hd : SymmetricTwoDesign B D K lam) (I : Labels) :
    designMoment B (designMu B D K) I =
      (((D.filter fun H => I ⊆ H).card : ℝ) +
        (if I ⊆ ∅ then ((B.card : ℝ) - K) * ((K : ℝ) - 1) else 0)) / designTotal B K := by
  unfold designMu
  rw [designMoment_add_div,
    designMoment_family _ _ _ (fun H hH => mem_powerset.mpr (hd.block_subset H hH)),
    designMoment_point_mass _ _ _ (empty_subset B), mul_one]

private theorem SymmetricTwoDesign.mass_nonneg (hd : SymmetricTwoDesign B D K lam) :
    (∀ H, 0 ≤ designNu B K lam H) ∧ ∀ H, 0 ≤ designMu B D K H := by
  obtain ⟨hK, hv, hlam, hlk⟩ := hd.parameters
  refine ⟨fun H => div_nonneg (add_nonneg ?_ ?_) hd.total_pos.le,
    fun H => div_nonneg (add_nonneg ?_ ?_) hd.total_pos.le⟩
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · split_ifs <;> norm_num
  · split_ifs
    · exact mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hK.le)
    · exact le_rfl

theorem SymmetricTwoDesign.laws (hd : SymmetricTwoDesign B D K lam) :
    IsLaw B.powerset (designNu B K lam) ∧ IsLaw B.powerset (designMu B D K) := by
  have hp : designMoment B (designNu B K lam) ∅ = 1 := by
    rw [hd.nu_moment]
    simp only [empty_subset, filter_true, if_true, singletonCard, hd.total_eq,
      div_self hd.total_pos.ne']
  have hq : designMoment B (designMu B D K) ∅ = 1 := by
    rw [hd.mu_moment]
    simp only [empty_subset, filter_true, if_true, hd.symmetric]
    change designTotal B K / designTotal B K = 1
    exact div_self hd.total_pos.ne'
  exact ⟨⟨fun H _ => hd.mass_nonneg.1 H, by simpa [designMoment] using hp⟩,
    ⟨fun H _ => hd.mass_nonneg.2 H, by simpa [designMoment] using hq⟩⟩

private theorem pass_single_formula (B : Labels) (p : Law) (i : ℕ) :
    pass B p {i} = designMoment B p ∅ - designMoment B p {i} := by
  unfold pass atom designMoment
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro H _
  by_cases h : i ∈ H <;> simp [singleton_subset_iff, h]

private theorem pass_pair_formula (B : Labels) (p : Law) (i j : ℕ) :
    pass B p {i,j} = designMoment B p ∅ - designMoment B p {i} -
      designMoment B p {j} + designMoment B p {i,j} := by
  unfold pass atom designMoment
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro H _
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;>
    simp [insert_subset_iff, singleton_subset_iff, hi, hj]

private theorem SymmetricTwoDesign.moment_single (hd : SymmetricTwoDesign B D K lam)
    {i : ℕ} (hi : i ∈ B) :
    designMoment B (designNu B K lam) {i} = designMoment B (designMu B D K) {i} := by
  rw [hd.nu_moment, hd.mu_moment, filter_singles_single B hi]
  simp [singleton_subset_iff, hd.points i hi, hi]

private theorem SymmetricTwoDesign.moment_pair (hd : SymmetricTwoDesign B D K lam)
    {i j : ℕ} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
    designMoment B (designNu B K lam) {i,j} = designMoment B (designMu B D K) {i,j} := by
  rw [hd.nu_moment, hd.mu_moment, filter_singles_pair B hne]
  simp [insert_subset_iff, singleton_subset_iff, hd.pairs i hi j hj hne, hi, hj]

theorem SymmetricTwoDesign.match_two (hd : SymmetricTwoDesign B D K lam) :
    Match B 2 (designNu B K lam) (designMu B D K) := by
  have htotal : designMoment B (designNu B K lam) ∅ =
      designMoment B (designMu B D K) ∅ := by
    simpa [designMoment] using hd.laws.1.2.trans hd.laws.2.2.symm
  intro I hI hc
  rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 by omega) with h0 | h1 | h2
  · have hI0 := card_eq_zero.mp h0
    subst I
    rw [pass_empty hd.laws.1, pass_empty hd.laws.2]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    rw [pass_single_formula, pass_single_formula, htotal, hd.moment_single (hI (mem_singleton_self _))]
  · obtain ⟨i, j, hne, rfl⟩ := card_eq_two.mp h2
    have hi : i ∈ B := hI (mem_insert_self _ _)
    have hj : j ∈ B := hI (mem_insert_of_mem (mem_singleton_self _))
    rw [pass_pair_formula, pass_pair_formula, htotal, hd.moment_single hi,
      hd.moment_single hj, hd.moment_pair hi hj hne]

theorem SymmetricTwoDesign.nu_support (hd : SymmetricTwoDesign B D K lam) :
    support B (designNu B K lam) = insert B (singles B) := by
  obtain ⟨_, _, hlam, hlk⟩ := hd.parameters
  ext H
  simp only [mem_support, mem_insert, designNu, div_pos_iff_of_pos_right hd.total_pos]
  by_cases hE : H = B
  · subst H
    simp only [if_true, true_or]
    have hn : 0 ≤ (if B ∈ singles B then (K : ℝ) - lam else 0) := by split_ifs <;> linarith
    exact ⟨fun _ => trivial, fun _ => ⟨Subset.rfl, by linarith⟩⟩
  · by_cases hS : H ∈ singles B
    · simp [hE, hS, sub_pos.mpr hlk, mem_powerset.mp (singles_subset_powerset B hS)]
    · simp [hE, hS]

theorem SymmetricTwoDesign.mu_support (hd : SymmetricTwoDesign B D K lam) :
    support B (designMu B D K) = insert ∅ D := by
  obtain ⟨hK, hv, _, _⟩ := hd.parameters
  ext H
  simp only [mem_support, mem_insert, designMu, div_pos_iff_of_pos_right hd.total_pos]
  by_cases hE : H = ∅
  · subst H
    simp only [if_true, true_or, empty_subset, true_and]
    have hn : 0 ≤ (if (∅ : Labels) ∈ D then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact iff_true_intro (add_pos_of_nonneg_of_pos hn (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hK)))
  · by_cases hD : H ∈ D
    · simp [hE, hD, hd.block_subset H hD]
    · simp [hE, hD]

theorem SymmetricTwoDesign.equality (hd : SymmetricTwoDesign B D K lam) :
    Minimal B (designNu B K lam) ∧ 0 < pass B (designMu B D K) B ∧
    (support B (designNu B K lam)).card = cost B.card 2 ∧
    (support B (designMu B D K)).card = cost B.card 2 := by
  have hK : 1 < K := by have := hd.positive_index; have := hd.index_lt; omega
  have hv := hd.block_lt
  have hν := hd.nu_support
  have hμ := hd.mu_support
  have hBn : B ∉ singles B := by
    intro h
    obtain ⟨i, _, he⟩ := (mem_singles B B).mp h
    have : B.card = 1 := by simp [he]
    omega
  have h0n : (∅ : Labels) ∉ singles B := by
    intro h
    obtain ⟨i, _, he⟩ := (mem_singles B ∅).mp h
    simp at he
  have hB0 : B ≠ ∅ := by
    intro h
    rw [h, card_empty] at hv
    omega
  have h0D : (∅ : Labels) ∉ D := by
    intro h
    have := hd.block_card ∅ h
    rw [card_empty] at this
    omega
  refine ⟨(minimal_iff hd.laws.1).mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [designNu, h0n, hB0.symm]
  · rw [hν]
    exact subset_insert B _
  · rw [pass_full]
    exact (mem_support.mp (by rw [hμ]; exact mem_insert_self ∅ D)).2
  · rw [hν, card_insert_of_notMem hBn, singletonCard]
    unfold cost
    omega
  · rw [hμ, card_insert_of_notMem h0D, hd.symmetric]
    unfold cost
    omega

theorem SymmetricTwoDesign.no_three_core (hd : SymmetricTwoDesign B D K lam) (hv : 3 < B.card) :
    ¬ ∃ S ⊆ B, S.card = 3 ∧
      ∀ H ∈ support B (designNu B K lam), H ⊆ S ∨ H.card = 1 := by
  rintro ⟨S, _, hc, hall⟩
  have hB : B ∈ support B (designNu B K lam) := by rw [hd.nu_support]; exact mem_insert_self _ _
  rcases hall B hB with hs | hs
  · have := card_le_card hs
    omega
  · omega

end
end ConstrainedZeta.Hidden.B5
