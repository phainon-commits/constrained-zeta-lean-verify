import Analysis.A5Nodes
import Analysis.A5Mix
import Analysis.A5Threshold

/-! Exact criterion with both upper endpoints fixed to 1 (Volume II A5). -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open MeasureTheory Set
noncomputable section
variable {k : ℕ} {δ L : ℝ}

def fullRangePair (k : ℕ) (L δ : ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, LipschitzOnWith L.toNNReal f (Icc 0 1) ∧
    LipschitzOnWith L.toNNReal g (Icc 0 1) ∧
    f '' Icc 0 1 = Icc 0 1 ∧ g '' Icc 0 1 = Icc δ 1 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ k → (∫ x in (0:ℝ)..1, f x ^ i) = ∫ x in (0:ℝ)..1, g x ^ i

theorem a5_sufficient (hk : 0 < k) (hδ : 0 < δ) (hu : δ < 1) (hL : 0 < L)
    (hj : J k 1 L δ ≤ 1 - (1-δ)/L) : fullRangePair k L δ := by
  let v := lobatto k δ 1
  let w := lobattoWeight k δ 1 L
  let u := fun j : Fin (k+1) => if Even j.val then w j else 0
  let t := fun j => u j - w j
  let r := 1 - (1-δ)/L - J k 1 L δ
  have hr : 0 ≤ r := sub_nonneg.mpr hj
  have hv (j) : v j ∈ Icc δ 1 := lobatto_mem hk hu j
  have hv0 (j) : v j ∈ Icc 0 1 := ⟨hδ.le.trans (hv j).1, (hv j).2⟩
  have hp (j) : 0 ≤ u j := by
    unfold u
    split
    · exact lobattoWeight_even hk hδ.le hu hL j ‹_›
    · exact le_rfl
  have hn (j) : 0 ≤ t j := by
    unfold t u
    split
    · exact sub_nonneg.mpr le_rfl
    · exact sub_nonneg.mpr (lobattoWeight_odd hk hδ.le hu hL j (Nat.not_even_iff_odd.mp ‹_›))
  have he (i : ℕ) (hi : i ≤ k) :
      lineMoment 0 1 L v t δ r i = lineMoment δ 1 L v u δ r i := by
    have hm : ∑ j, w j * v j ^ i = (∫ x in (0:ℝ)..δ, x^i)/L :=
      lobattoWeight_moment hk hu L i hi
    have hc : Continuous (fun x : ℝ => x^i) := by fun_prop
    unfold lineMoment t
    simp_rw [sub_mul, Finset.sum_sub_distrib, hm]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 δ)
      (hc.intervalIntegrable δ 1), add_div]
    ring
  have h0 : lineMoment δ 1 L v u δ r 0 = 1 := by
    have hsu : ∑ j, u j = J k 1 L δ := lobattoWeight_J hk hδ hu hL
    rw [lineMoment_zero, hsu]
    unfold r
    ring
  obtain ⟨f,hf,hf',hf''⟩ := realize_lineMoment zero_le_one hL hv0 hn ⟨hδ.le,hu.le⟩ hr
    ((he 0 (Nat.zero_le _)).trans h0)
  obtain ⟨g,hg,hg',hg''⟩ := realize_lineMoment hu.le hL hv hp ⟨le_rfl,hu.le⟩ hr h0
  have hc : L.toNNReal = ⟨L,hL.le⟩ := by ext; exact Real.coe_toNNReal _ hL.le
  unfold fullRangePair
  rw [hc]
  exact ⟨f,g,hf,hg,hf',hg',fun i _ hi => (hf'' i).trans ((he i hi).trans (hg'' i).symm)⟩

theorem A5 (hk : 0 < k) (hδ : 0 < δ) (hu : δ < 1) (hL : 1 < L) :
    fullRangePair k L δ ↔ J k 1 L δ ≤ 1 - (1-δ)/L := by
  have h : 0 < L := zero_lt_one.trans hL
  refine ⟨?_, a5_sufficient hk hδ hu h⟩
  rintro ⟨f,g,hf,hg,hr,hs,hm⟩
  have hc : L.toNNReal = ⟨L,h.le⟩ := by ext; exact Real.coe_toNNReal _ h.le
  rw [hc] at hf hg
  exact a5_necessary hk hδ hu h hf hr hg hs hm

theorem A5_maximum (hk : 0 < k) (hL : 1 < L) :
    ∃ t ∈ Ioo (0:ℝ) 1, J k 1 L t = 1 - (1-t)/L ∧
      IsGreatest {x ∈ Ioo (0:ℝ) 1 | fullRangePair k L x} t := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := a5_unique_root hk hL
  refine ⟨t,ht,he,⟨ht,(A5 hk ht.1 ht.2 hL).mpr he.le⟩,?_⟩
  rintro x ⟨hx,hp⟩
  exact (a5_le_iff_of_root hk (zero_lt_one.trans hL) ht he ⟨hx.1.le,hx.2⟩).mp
    ((A5 hk hx.1 hx.2 hL).mp hp)

theorem A5_one (hδ : 0 < δ) (hu : δ < 1) :
    fullRangePair 1 2 δ ↔ δ ≤ Real.sqrt 3 - 1 :=
  (A5 (by decide) hδ hu (by norm_num)).trans (a5_sqrt_iff ⟨hδ.le,hu⟩)

end
end ConstrainedZeta.Hidden.Endpoint
