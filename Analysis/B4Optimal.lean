import Analysis.B4Trade
import Analysis.B4Lower
import Analysis.B4Sample
import Analysis.B4Scale
import Analysis.B4CubeData
import Analysis.B4Upper

/-! Volume II, B4. The parity trade uses equally weighted copies, so a
single regular grid suffices. The short witness R may be prescribed. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open Filter Real Finset
noncomputable section

variable {U R : Labels} {b d q M k : ℕ}

structure B4Regular (U : Labels) (d : ℕ) (h : ℝ) (V : ℕ → Point d → ℝ) : Prop where
  lip : ∀ i, LipschitzWith 1 (V i)
  bounds : ∀ i x, 0 ≤ V i x ∧ V i x ≤ h
  mean : ∀ x, ∑ i ∈ U, V i x = (U.card : ℝ) * (h / 2)
  gap : ∀ S, Excludes d V S → ∀ x ∈ cube d, ∃ i ∈ S, h / 2 ≤ V i x

theorem b4_regular (hc : M ≤ q^d) (hM : 0 < M) (A : Fin M → Labels)
    (hu : U.card = 2*b) (ha : ∀ j, A j ∈ U.powersetCard b) :
    B4Regular U d (rho q) (cubeViol hc A) :=
  ⟨cubeViol_lipschitz hc A, fun i x => ⟨cubeViol_nonneg hc A i x, cubeViol_le_rho hc A i x⟩,
    cubeViol_sum hc A hu ha, fun S h =>
      (cubeViol_cover_iff hc A S hM).mp ((cubeViol_excludes_iff hc A S hM).mpr h)⟩

private theorem minimize {V : ℕ → Point d → ℝ} {T : Labels} (ht : T ⊆ U)
    (he : Excludes d V T) : ∃ s, CubeShortest U d V s ∧ s ≤ T.card := by
  classical
  let P (s : ℕ) := ∃ S ⊆ U, S.card = s ∧ Excludes d V S
  have ht' : P T.card := ⟨T,ht,rfl,he⟩
  have h : ∃ s, P s := ⟨_,ht'⟩
  exact ⟨Nat.find h, ⟨Nat.find_spec h, fun S hs hS =>
    Nat.find_min' h (show P S.card from ⟨S,hs,rfl,hS⟩)⟩, Nat.find_min' h ht'⟩

structure B4Witness (U R : Labels) (k d s : ℕ) (c C : ℝ)
    (hc : M ≤ q^d) (A B : Fin M → Labels) : Prop where
  copies : M = U.card^(2*k+1) * 2^(k+1)
  positive : 0 < rho q
  small : rho q < 1
  scale : c * (U.card:ℝ)^(-(((2*k+1:ℕ):ℝ)/d)) ≤ rho q ∧
    rho q ≤ (U.card:ℝ)^(-(((2*k+1:ℕ):ℝ)/d))
  data : GridData U k hc A B
  left : B4Regular U d (rho q) (cubeViol hc A)
  right : B4Regular U d (rho q) (cubeViol hc B)
  prescribed : Excludes d (cubeViol hc A) R
  short : CubeShortest U d (cubeViol hc A) (k+1)
  long : CubeShortest U d (cubeViol hc B) s
  error : |(s:ℝ) - (d:ℝ)*log (1/rho q) / log 2| ≤ C * log (log (1/rho q))

/-- For every sufficiently large even label count, the two actual minima
have the claimed separation. Both constants are uniform in U, R and b.
The construction also works for order zero. -/
theorem b4_optimal (k : ℕ) (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ U R : Labels,
      U.card = 2*b → R ∈ U.powersetCard (k+1) →
      ∃ (q M s : ℕ) (hc : M ≤ q^d) (A B : Fin M → Labels), B4Witness U R k d s c C hc A B := by
  obtain ⟨C,δ,hC,hδ,upper⟩ := b4_universal_upper hd
  have hl := loss_pos hd (k+1)
  refine ⟨(gridCost (k+1))⁻¹, C + loss d (k+1), by unfold gridCost; positivity, add_pos hC hl, ?_⟩
  let p := 2*k+1
  have hp : 1 ≤ p := by unfold p; omega
  filter_upwards [eventually_ge_atTop (k+1), sample_index p (k+1) hp,
    side_eventually hd hp (k+1) hδ] with b hb sample scale
  intro U R hu hr
  obtain ⟨hr,hrc⟩ := mem_powersetCard.mp hr
  obtain ⟨n,hn,hn',hprob,hest⟩ := sample
  obtain ⟨D,hD,miss⟩ := many_misses hu (by omega) hn' hprob
  obtain ⟨A,B,pair⟩ := parity_trade hu hr (by omega) (by omega) D hD miss
  let q := side d p (k+1) (2*b)
  obtain ⟨capacity,hs⟩ := side_spec hd (show 1 ≤ 2*b by omega) p (k+1)
  have hc : (2*b)^p * 2^R.card ≤ q^d := by rw [hrc]; exact capacity
  have hb' : 0 < b := by omega
  have hM : 0 < (2*b)^p * 2^R.card := by positivity
  have reg := b4_regular hc hM B hu pair.right
  have hu' : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨T,hT,hex,ht⟩ := upper (rho q) (rho_pos _) scale.1 U _ hu'
    (fun i _ => (reg.lip i).lipschitzOnWith) (fun i _ x _ => reg.bounds i x)
    (fun x _ => by rw [reg.mean,mul_comm])
  obtain ⟨s,hmin,hst⟩ := minimize hT hex
  have hR := (cubeViol_excludes_iff hc A R hM).mp pair.cover
  refine ⟨q,_,s,hc,A,B,⟨by rw [hu,hrc], rho_pos _, rho_lt_one _, by rw [hu]; exact hs,
    grid_data hc A B (fun I hi => pair.match_low I (by omega)),
    b4_regular hc hM A hu pair.left, reg, hR, ⟨⟨R,hr,hrc,hR⟩,?_⟩,hmin,?_⟩⟩
  · intro S hs he
    rw [← hrc]
    exact pair.short_lower (by omega) S hs ((cubeViol_excludes_iff hc A S hM).mpr he)
  · obtain ⟨S,hs,he,hx⟩ := hmin.1
    have hm := pair.lower S hs ((cubeViol_excludes_iff hc B S hM).mpr hx)
    rw [hrc,he] at hm
    have hn'' : (p:ℝ)*log ((2*b:ℕ):ℝ) / log 2 -
        4 * log (log ((2*b:ℕ):ℝ)) / log 2 ≤ n := by push_cast; exact hest
    have hlow : (d:ℝ)*log (1/rho q) / log 2 - loss d (k+1)*log (log (1/rho q)) ≤ s :=
      transfer_lower hd hp (by omega : 2 ≤ 2*b) (k+1) n s hm hn'' scale.2
    have hhi := le_trans (show (s:ℝ) ≤ T.card by exact_mod_cast hst) ht
    have he' : 0 ≤ log (log (1/rho q)) := le_trans zero_le_one scale.2
    rw [abs_le,add_mul]
    constructor <;> linarith only [hlow,hhi,mul_nonneg hl.le he',mul_nonneg hC.le he']

/-- No smaller leading coefficient works, even with an arbitrary fixed
nonnegative log-log allowance. The counterexamples have arbitrarily small
positive margin and can be taken from the indistinguishable pairs above. -/
theorem b4_sharp (k : ℕ) (hd : 0 < d) {a D δ : ℝ}
    (ha : a < (d:ℝ) / log 2) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ (h : ℝ) (U : Labels) (V : ℕ → Point d → ℝ), 0 < h ∧ h < δ ∧ U.Nonempty ∧
      B4Regular U d h V ∧ (∃ T ⊆ U, Excludes d V T) ∧
      ∀ S ⊆ U, Excludes d V S →
        a * log (1/h) + D * log (log (1/h)) < (S.card:ℝ) := by
  obtain ⟨c,C,_,hC,hw⟩ := b4_optimal k hd
  let L := (d:ℝ) / log 2
  have hL : 0 < L - a := sub_pos.mpr ha
  have hsum := add_pos_of_pos_of_nonneg hC hD
  let ε := (L-a)/(2*(C+D))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (isLittleO_log_id_atTop.bound (show 0 < ε by
    unfold ε; positivity))
  have ht : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb,hb',hf⟩ := ((eventually_ge_atTop (k+1)).and
    ((ht.eventually_gt_atTop ((d:ℝ) * max K (log (1/δ)))).and hw)).exists
  let U := range (2*b)
  have hu : U.card = 2*b := card_range _
  obtain ⟨q,M,s,hc,A,B,H⟩ := hf U (range (k+1)) hu
    (mem_powersetCard.mpr ⟨range_mono (by omega),card_range _⟩)
  let x := log (1/rho q)
  have hx : 0 < x := log_pos ((one_lt_div H.positive).mpr H.small)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hm : log b ≤ log U.card := log_le_log hb0 (by exact_mod_cast (by omega : b ≤ U.card))
  have hm0 : 0 < (U.card:ℝ) := by exact_mod_cast (by omega : 0 < U.card)
  have hpow := log_le_log H.positive H.scale.2
  rw [log_rpow hm0] at hpow
  have hbound : max K (log (1/δ)) < x := by
    apply lt_of_mul_lt_mul_left _ hd'.le
    refine hb'.trans_le (hm.trans ?_)
    unfold x
    rw [one_div, log_inv]
    have hmul := mul_le_mul_of_nonneg_left hpow hd'.le
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ hd'.ne'] at hmul
    have h1 : (1:ℝ) ≤ ((2*k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k+1)
    linarith [mul_le_mul_of_nonneg_right h1 (log_nonneg
      (show (1:ℝ) ≤ U.card by exact_mod_cast (by omega : 1 ≤ U.card)))]
  have hδ' : log (1/δ) < log (1/rho q) := (le_max_right _ _).trans_lt hbound
  rw [one_div,one_div,log_inv,log_inv,neg_lt_neg_iff] at hδ'
  obtain ⟨T,hT,_,he⟩ := H.long.1
  refine ⟨rho q,U,cubeViol hc B,H.positive,(log_lt_log_iff H.positive hδ).mp hδ',
    card_pos.mp (by omega),H.right,⟨T,hT,he⟩,?_⟩
  intro S hs hex
  have hsmall := hK x ((le_max_left _ _).trans hbound.le)
  change ‖log x‖ ≤ ε * ‖x‖ at hsmall
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx] at hsmall
  have hl := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall) hsum.le
  have heq : (C+D) * (ε*x) = (L-a)*x / 2 := by unfold ε; field_simp
  rw [heq] at hl
  have hr : -(C*log x) ≤ (s:ℝ) - (d:ℝ)*x/log 2 := (abs_le.mp H.error).1
  rw [mul_div_right_comm] at hr
  change -(C*log x) ≤ (s:ℝ) - L*x at hr
  have hle : (s:ℝ) ≤ S.card := by exact_mod_cast H.long.2 S hs hex
  change a*x + D*log x < (S.card:ℝ)
  linarith only [hl,hr,hle,mul_pos hL hx]

end
end ConstrainedZeta.Hidden
