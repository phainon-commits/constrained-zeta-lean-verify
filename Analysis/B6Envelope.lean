import Analysis.B6Reference
import Analysis.B6Perturb

/-! From per-test accuracy to average accuracy, and exact saturation by
the perturbation. Positive nonuniform references have their own threshold. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5
noncomputable section

variable {B : Labels} {J : Finset ℕ} {p q : Law} {k j r : ℕ} {ε : ℝ}

theorem avg_delta (hr : r ≤ B.card) {v : ℝ}
    (h : ∀ I ⊆ B, I.card = r → pass B q I - pass B p I = v) :
    avg B q r - avg B p r = v := by
  have hc : (0:ℝ) < B.card.choose r := by exact_mod_cast Nat.choose_pos hr
  unfold avg
  rw [← sub_div,← sum_sub_distrib]
  rw [sum_congr rfl (g := fun _ => v) (fun I hi =>
    h I (mem_powersetCard.mp hi).1 (mem_powersetCard.mp hi).2),
    sum_const,nsmul_eq_mul,card_powersetCard]
  exact mul_div_cancel_left₀ v hc.ne'

theorem each_to_avg (hr : r ≤ B.card) (hJ : r ∈ J) (he : closeEach B p q J ε) :
    closeAvg B p q r ε := by
  have hc : (0:ℝ) < B.card.choose r := by exact_mod_cast Nat.choose_pos hr
  unfold closeAvg avg
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _I ∈ B.powersetCard r, ε := by
      refine sum_le_sum fun I hi => ?_
      obtain ⟨hb,hc⟩ := mem_powersetCard.mp hi
      exact he I hb (by rwa [hc])
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]

/-- Both extreme errors are reached, and every retained order is controlled
test by test. -/
structure Attains (B : Labels) (p q : Law) (J : Finset ℕ) (k j : ℕ) (ε : ℝ) : Prop where
  law : IsLaw B.powerset q
  mass : pass B q B = coeff B.card k j * ε
  each : closeEach B p q J ε
  errors : ∀ I ⊆ B, pass B q I - pass B p I = ε * profile k j I.card
  upper : avg B q k - avg B p k = ε
  lower : avg B q j - avg B p j = -ε

theorem attain (hp : singleRef B p) (o : Orders J B.card k j) (he : 0 ≤ ε)
    (hb : ∀ i ∈ B, perturbCost B.card k j * ε / B.card ≤ p {i}) :
    ∃ q : Law, Attains B p q J k j ε := by
  obtain ⟨q,hq,hm,hd⟩ := perturb hp o he hb
  refine ⟨q,hq,hm,?_,hd,?_,?_⟩
  · intro I hI hr
    rw [hd I hI,abs_mul,abs_of_nonneg he]
    exact mul_le_of_le_one_right he (o.profile_bound hr)
  · apply avg_delta (o.range _ o.top).2
    intro I hi hc
    rw [hd I hi,hc,o.profile_top,mul_one]
  · apply avg_delta (o.range _ o.lower).2
    intro I hi hc
    rw [hd I hi,hc,o.profile_lower,mul_neg_one]

theorem flat_attain (o : Orders J B.card k j) (he : 0 ≤ ε)
    (hsmall : perturbCost B.card k j * ε ≤ 1) :
    ∃ q : Law, Attains B (flat B) q J k j ε := by
  have hB := o.two_le
  apply attain (flat_ref (card_pos.mp (by omega))) o he
  intro i hi
  rw [flat_mass hi]
  exact div_le_div_of_nonneg_right hsmall (by positivity)

theorem positive_attain (hp : singleRef B p) (o : Orders J B.card k j)
    (hpos : ∀ i ∈ B, 0 < p {i}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      ∃ q : Law, Attains B p q J k j ε := by
  have hB := o.two_le
  have hb : (0:ℝ) < B.card := by exact_mod_cast (by omega : 0 < B.card)
  obtain ⟨x,hx,hmin⟩ := exists_min_image B (fun i => p {i}) (card_pos.mp (by omega))
  refine ⟨p {x} * B.card / perturbCost B.card k j,
    div_pos (mul_pos (hpos x hx) hb) o.perturb_pos,fun ε he hδ => ?_⟩
  apply attain hp o he
  intro i hi
  refine le_trans ?_ (hmin i hi)
  rw [div_le_iff₀ hb,mul_comm]
  exact (le_div_iff₀ o.perturb_pos).mp hδ

end
end ConstrainedZeta.Hidden.B6
