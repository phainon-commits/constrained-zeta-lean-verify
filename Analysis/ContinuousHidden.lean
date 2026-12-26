import Analysis.ZetaBridge
import Analysis.ZetaJetLimit
import Analysis.ZetaEquivalence

/-! Volume 2B §2, B3. The first coordinate gives disjoint slabs in every
positive dimension. Their inner plateaux have probability rho N per copy. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {U R : Labels} {d b k N : ℕ} {A B : Fin N → Labels}

structure Agree (U : Labels) (k : ℕ) (v v' : ℕ → Point d → ℝ) : Prop where
  jets : Same U k (fun u => Real.log (Z (uniformCube d) U v u))
    (fun u => Real.log (Z (uniformCube d) U v' u)) ∧
    Same U k (Z (uniformCube d) U v) (Z (uniformCube d) U v')
  data : ∀ L : List ℕ, (∀ i ∈ L, i ∈ U) → L.length ≤ k →
    observable (uniformCube d) U v L = observable (uniformCube d) U v' L ∧
    mixed L (logZ (uniformCube d) U v) 0 = mixed L (logZ (uniformCube d) U v') 0 ∧
    mixed L (Z (uniformCube d) U v) 0 = mixed L (Z (uniformCube d) U v') 0

theorem agree_of_moments {v v' : ℕ → Point d → ℝ}
    (hv : Admissible (uniformCube d) U v) (hv' : Admissible (uniformCube d) U v')
    (h : ∀ L : List ℕ, (∀ i ∈ L, i ∈ U) → L.length ≤ k →
      moment (uniformCube d) v L = moment (uniformCube d) v' L) :
    Agree U k v v' := by
  have j := matching_jets _ _ _ _ hv hv' k h
  refine ⟨j,?_⟩
  intro L hs hn
  rw [derivative_formula _ _ _ hv L hs, derivative_formula _ _ _ hv' L hs]
  exact ⟨h L hs hn,by simpa [Z] using j.1.mixed_eq L hn hs,j.2.mixed_eq L hn hs⟩

theorem admissible_heat (c : Fin d) (A : Fin N → Labels) (t : ℕ → ℝ)
    (ht : ∀ i ∈ U, 0 ≤ t i) : Admissible (uniformCube d) U (heat c A t) :=
  ⟨fun i _ => (continuous_heat c A t i).measurable, fun i hi => Eventually.of_forall
    (fun x => ⟨heat_nonneg c A t i x,heat_le_one c A t i x (ht i hi)⟩)⟩

/-- Both systems live on the same probability cube. All quantities refer
to the actual analytic functions and the actual critical sets. -/
structure ContinuousPair (U R : Labels) (b k : ℕ) (c : Fin d) (A B : Fin N → Labels) : Prop where
  copies : 0 < N
  amplitude : 0 < rho N ∧ rho N < 1
  short : Realizes U b (shortMass b (k+1) R) (k+1) c A
  long : Realizes U b (longMass b) (b+1) c B
  hidden : Excludes d (viol c A) R
  soft : ∀ t : ℕ → ℝ, (∀ i ∈ U, 0 ≤ t i) → Agree U k (heat c A t) (heat c B t)
  hard : Agree U k (zeroWeight (residual c A)) (zeroWeight (residual c B))
  factors : ∀ L : List (ℕ × ℝ), (∀ i ∈ L.map Prod.fst, i ∈ U) → L.length ≤ k →
    (∫ x, (L.map (fun p => heat c A (fun _ => p.2) p.1 x)).prod ∂uniformCube d) =
      ∫ x, (L.map (fun p => heat c B (fun _ => p.2) p.1 x)).prod ∂uniformCube d
  joint : ∀ I : Labels, I ⊆ U → I.card ≤ k →
    ∀ F : (ℕ → ℝ) → ℝ, Continuous F →
      (∀ x y, (∀ i ∈ I, x i = y i) → F x = F y) →
      (∫ x, F (fun i => viol c A i x) ∂uniformCube d) =
        ∫ x, F (fun i => viol c B i x) ∂uniformCube d

theorem joint_slab (c : Fin d) (A B : Fin N → Labels) (I : Labels)
    (h : ∀ f : Labels → ℝ, ∑ j, f (A j ∩ I) = ∑ j, f (B j ∩ I))
    (F : (ℕ → ℝ) → ℝ) (hf : Continuous F)
    (hi : ∀ x y, (∀ i ∈ I, x i = y i) → F x = F y) :
    (∫ x, F (fun i => viol c A i x) ∂uniformCube d) =
      ∫ x, F (fun i => viol c B i x) ∂uniformCube d := by
  have hm (T : Fin N → Labels) : Measurable (fun y => F (fun i => slab T i y)) := by
    apply Continuous.measurable
    apply hf.comp
    apply continuous_pi
    intro i
    have hl : LipschitzWith 1 (slab T i) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      simpa [Real.dist_eq] using slab_lipschitz T i x y
    exact hl.continuous
  exact (cube_integral c _ (hm A)).trans
    ((integral_slab_eq_of_marginal A B I F hf hi h).trans (cube_integral c _ (hm B)).symm)

/-- B3 for every k ≥ 1, b ≥ k+1 and dimension d ≥ 1, and for any
prescribed hidden certificate R. The amplitude and both systems are constructed. -/
theorem b3_continuous (hd : 0 < d) (hu : U.card = 2*b) (hk : 1 ≤ k) (hb : k+1 ≤ b)
    (hR : R ∈ U.powersetCard (k+1)) :
    ∃ (N : ℕ) (A B : Fin N → Labels), ContinuousPair U R b k (⟨0,hd⟩ : Fin d) A B := by
  let c : Fin d := ⟨0,hd⟩
  obtain ⟨N,A,B,a,q⟩ := common_slots hu hk hb hR
  obtain ⟨hl,hs,_,_,_,hit,ms,ml,_⟩ := b1_hidden_short_proof hu hk hb hR
  have sa := realize_slots c hu a hs ms
  have sb := realize_slots c hu q hl ml
  have marg (L : List ℕ) (hi : ∀ i ∈ L, i ∈ U) (hn : L.length ≤ k) :=
    slots_marginal (I := L.toFinset) hu hb hR a q
      (fun i h => hi i (List.mem_toFinset.mp h)) (L.toFinset_card_le.trans hn)
  refine ⟨N,A,B,a.size,⟨rho_pos N,rho_lt_one N⟩,sa,sb,(sa.cover R).mp hit,?_,?_,?_,?_⟩
  · intro t ht
    apply agree_of_moments (admissible_heat c A t ht) (admissible_heat c B t ht)
    exact fun L hi hn => integral_heat_prod_eq c A B t L (marg L hi hn)
  · apply agree_of_moments
      (admissible_zero _ _ (fun i _ => (continuous_residual c A i).measurable))
      (admissible_zero _ _ (fun i _ => (continuous_residual c B i).measurable))
    intro L hi hn
    by_cases h : L = []
    · subst L
      simp [moment]
    · rw [hard_plateau c a L h, hard_plateau c q L h, hard_eq hu hb hR L hi (by omega)]
  · intro L hi hn
    exact integral_heat_factors_eq c A B L (marg _ hi (by simpa using hn))
  · intro I hi hn
    exact joint_slab c A B I (slots_marginal hu hb hR a q hi hn)

/-- A missed nonempty selection has strictly positive pass probability.
In particular there is no zero-measure loophole in the exclusion test. -/
theorem Realizes.positive_of_miss {c : Fin d} {p : Law} {n : ℕ}
    (model : Realizes U b p n c A) (hp : IsLaw (U.powersetCard b) p)
    (hn : 0 < N) (L : List ℕ) (hne : L ≠ []) (hl : ∀ i ∈ L, i ∈ U)
    (miss : ¬ Excludes d (viol c A) L.toFinset) :
    0 < observable (uniformCube d) U (zeroWeight (residual c A)) L := by
  rw [model.hard_value L hne hl,plateMass]
  have hnon : 0 ≤ hard U b p L := by
    unfold hard pattern
    apply Finset.sum_nonneg
    intro H hH
    split
    · exact hp.1 H hH
    · exact le_rfl
  have hne' : hard U b p L ≠ 0 := fun he =>
    miss ((model.cover _).mp ((hard_zero_iff_hits hp L).mp he))
  exact mul_pos (mul_pos (rho_pos N) (by exact_mod_cast hn)) (lt_of_le_of_ne hnon (Ne.symm hne'))

/-- The first potentially distinguishing order is attained on the cube. -/
theorem ContinuousPair.separates {c : Fin d}
    (pair : ContinuousPair U R b k c A B) (hu : U.card = 2*b)
    (hb : k+1 ≤ b) (hR : R ∈ U.powersetCard (k+1)) :
    observable (uniformCube d) U (zeroWeight (residual c A)) R.toList = 0 ∧
    0 < observable (uniformCube d) U (zeroWeight (residual c B)) R.toList := by
  have ⟨hru,hr⟩ := Finset.mem_powersetCard.mp hR
  have hl : ∀ i ∈ R.toList, i ∈ U := fun i hi => hru (Finset.mem_toList.mp hi)
  have hn : R.toList ≠ [] := by
    intro he
    have len := Finset.length_toList R
    rw [he,List.length_nil] at len
    omega
  constructor
  · rw [pair.short.hard_value _ hn hl, plateMass]
    have hp : IsLaw (U.powersetCard b) (shortMass b (k+1) R) :=
      ⟨fun _ _ => short_nonneg hb hr, short_normalized hu (by omega) hb hR⟩
    rw [(hard_zero_iff_hits hp _).mpr (by simpa using (pair.short.cover R).mpr pair.hidden),
      mul_zero]
  · apply pair.long.positive_of_miss ⟨fun H _ => (long_pos b H).le,long_normalized hu⟩
      pair.copies _ hn hl
    rw [Finset.toList_toFinset, ← pair.long.cover, long_hits_iff hu hru]
    omega

theorem cube_mixed_limit (c : Fin d) (A : Fin N → Labels) (L : List ℕ)
    (hl : ∀ i ∈ L, i ∈ U) :
    Tendsto (fun t : ℝ => mixed L (logZ (uniformCube d) U (heat c A (fun _ => t))) 0)
      atTop (𝓝 (mixed L (logZ (uniformCube d) U (zeroWeight (residual c A))) 0)) ∧
    Tendsto (fun t : ℝ => mixed L (Z (uniformCube d) U (heat c A (fun _ => t))) 0)
      atTop (𝓝 (mixed L (Z (uniformCube d) U (zeroWeight (residual c A))) 0)) :=
  tendsto_mixed_zeta _ _ (residual c A) (fun i _ => (continuous_residual c A i).measurable)
    (fun i _ => Eventually.of_forall (residual_nonneg c A i)) L hl

end
end ConstrainedZeta.Hidden
