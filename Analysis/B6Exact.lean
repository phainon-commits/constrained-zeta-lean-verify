import Analysis.B6Average
import Analysis.B6Concave
import Analysis.B6Envelope

/-! Volume II, B6. The best bound on all-pass mass under errors in average
moments, including attainment and a finite-candidate exclusion criterion. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset B5
noncomputable section

variable {B : Labels} {J : Finset ℕ} {p q : Law} {k j : ℕ} {ε : ℝ}

/-- Only the highest order and a minimizing lower order are needed. -/
theorem two_order_upper (hp : singleRef B p) (hq : IsLaw B.powerset q)
    (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ B.card)
    (ej : closeAvg B p q j ε) (ek : closeAvg B p q k ε) :
    pass B q B ≤ coeff B.card k j * ε := by
  let u := fun r => avg B q r - avg B p r
  have hu0 : u 0 = 0 := by simp [u,avg_zero hq,avg_zero hp.1]
  have ht : Third B.card u := by
    intro r hr
    unfold u
    rw [avg_single hp hr,avg_single hp (show r+2 ≤ B.card by omega),
        avg_single hp (show r+1 ≤ B.card by omega),avg_single hp (show r ≤ B.card by omega)]
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [avg_third hq r hr]
  have h := seq_upper hu0 ht hj hjk hk ej ek
  have hb : (0:ℝ) < B.card := by exact_mod_cast (by omega : 0 < B.card)
  unfold u at h
  rwa [avg_full,avg_single hp le_rfl,div_self hb.ne',sub_self,sub_zero] at h

theorem upper (hp : singleRef B p) (hq : IsLaw B.powerset q)
    (o : Orders J B.card k j) (he : ∀ r ∈ J, closeAvg B p q r ε) :
    pass B q B ≤ coeff B.card k j * ε :=
  two_order_upper hp hq (o.range j o.lower).1 o.lt (o.range k o.top).2
    (he j o.lower) (he k o.top)

theorem upper_each (hp : singleRef B p) (hq : IsLaw B.powerset q)
    (o : Orders J B.card k j) (he : closeEach B p q J ε) :
    pass B q B ≤ coeff B.card k j * ε :=
  upper hp hq o fun r hr => each_to_avg (o.range r hr).2 hr he

/-- Average tests cannot detect how the reference distributes its
singleton mass. The maximum is attained even for degenerate references. -/
theorem exact_average (hp : singleRef B p) (o : Orders J B.card k j)
    (he : 0 ≤ ε) (hsmall : perturbCost B.card k j * ε ≤ 1) :
    IsGreatest {v : ℝ | ∃ q : Law, IsLaw B.powerset q ∧
      (∀ r ∈ J, closeAvg B p q r ε) ∧ pass B q B = v} (coeff B.card k j * ε) := by
  obtain ⟨q,hq⟩ := flat_attain o he hsmall
  have hB := o.two_le
  have hf : singleRef B (flat B) := flat_ref (card_pos.mp (by omega))
  constructor
  · refine ⟨q,hq.law,?_,hq.mass⟩
    intro r hr
    have hl := (o.range r hr).2
    have ht := each_to_avg hl hr hq.each
    unfold closeAvg at *
    rwa [avg_single hp hl,← avg_single hf hl]
  · rintro _ ⟨t,ht,ha,rfl⟩
    exact upper hp ht o ha

theorem exact_each (hp : singleRef B p) (o : Orders J B.card k j)
    (he : 0 ≤ ε) (hb : ∀ i ∈ B, perturbCost B.card k j * ε / B.card ≤ p {i}) :
    IsGreatest {v : ℝ | ∃ q : Law, IsLaw B.powerset q ∧
      closeEach B p q J ε ∧ pass B q B = v} (coeff B.card k j * ε) := by
  obtain ⟨q,hq⟩ := attain hp o he hb
  refine ⟨⟨q,hq.law,hq.each,hq.mass⟩,?_⟩
  rintro _ ⟨t,ht,ha,rfl⟩
  exact upper_each hp ht o ha

/-- Selection of both orders and the sharp bound, with no minimizing
index or implicit threshold supplied by the caller. -/
theorem b6_sharp (B : Labels) (J : Finset ℕ) (hr : ∀ r ∈ J, 1 ≤ r ∧ r ≤ B.card)
    (hJ : 2 ≤ J.card) :
    ∃ k j, Orders J B.card k j ∧ 0 < coeff B.card k j ∧
      (∀ (p q : Law) (ε : ℝ), singleRef B p → IsLaw B.powerset q →
        closeAvg B p q j ε → closeAvg B p q k ε → pass B q B ≤ coeff B.card k j * ε) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
        ∃ q : Law, Attains B (flat B) q J k j ε) := by
  obtain ⟨k,j,o⟩ := orders_exist hr hJ
  refine ⟨k,j,o,o.coeff_pos,fun p q ε hp hq =>
    two_order_upper hp hq (o.range _ o.lower).1 o.lt (o.range _ o.top).2,
    1 / perturbCost B.card k j,one_div_pos.mpr o.perturb_pos,fun ε he hd => ?_⟩
  exact flat_attain o he (by rw [mul_comm]; exact (le_div_iff₀ o.perturb_pos).mp hd)

/-- A strict bound below one atom rules out every all-pass candidate,
including in the presence of repeated failure patterns. -/
theorem finite_exclusion {ι : Type*} {D : Finset ι} (hd : D.Nonempty) (F : ι → Labels)
    (hp : singleRef B p) (o : Orders J B.card k j)
    (he : ∀ r ∈ J, closeAvg B p (project D (fun _ => 1/(D.card:ℝ)) F B) r ε)
    (hsmall : coeff B.card k j * ε < 1/(D.card:ℝ)) :
    ∀ i ∈ D, ¬ Disjoint (F i) B := by
  have hD : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  have hq : IsLaw B.powerset (project D (fun _ => 1/(D.card:ℝ)) F B) :=
    project_isLaw (by intros; positivity) (by rw [sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀ hD.ne'])
  have h := (upper hp hq o he).trans_lt hsmall
  rw [pass_project Subset.rfl] at h
  intro i hi hs
  have hh := single_le_sum (f := fun i => if Disjoint (F i) B then 1/(D.card:ℝ) else 0)
    (fun i _ => by split <;> positivity) hi
  rw [if_pos hs] at hh
  exact h.not_ge hh

end
end ConstrainedZeta.Hidden.B6
