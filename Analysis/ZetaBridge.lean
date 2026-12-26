import Analysis.ZetaFormula
import Analysis.ZetaLimit
import Analysis.DiscreteHard
import Analysis.SlabMoments

/-! The analytic derivatives recover discrete tests and the mass of the
continuous zero plateaux. All functions use the actual probability measures. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {U R : Labels} {b N d k : ℕ}
  {p : Law} {A B : Fin N → Labels}

def zeroWeight (r : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ :=
  if r i x = 0 then 1 else 0

theorem admissible_zero (μ : Measure X) (r : ℕ → X → ℝ)
    (hr : ∀ i ∈ U, Measurable (r i)) :
    Admissible μ U (zeroWeight r) := by
  constructor
  · intro i hi
    exact Measurable.ite (measurableSet_eq_fun (hr i hi) measurable_const)
      measurable_const measurable_const
  · intro i _
    exact Eventually.of_forall fun x => by unfold zeroWeight; split <;> simp

theorem observable_limit (μ : Measure X) [IsProbabilityMeasure μ] (r : ℕ → X → ℝ)
    (hr : ∀ i ∈ U, Measurable (r i)) (hn : ∀ i ∈ U, ∀ᵐ x ∂μ, 0 ≤ r i x)
    (L : List ℕ) (hl : ∀ i ∈ L, i ∈ U) :
    Tendsto (fun t : ℝ => observable μ U (fun i x => Real.exp (-t * r i x)) L)
      atTop (𝓝 (observable μ U (zeroWeight r) L)) := by
  rw [derivative_formula μ U _ (admissible_zero μ r hr) L hl]
  have h := tendsto_integral_exp_neg_residual μ r L (fun i hi => hr i (hl i hi))
    (fun i hi => hn i (hl i hi))
  rw [integral_zero_indicator_eq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine (derivative_formula μ U _ ⟨?_,?_⟩ L hl).symm
  · intro i hi
    exact (measurable_const.mul (hr i hi)).exp
  · intro i hi
    filter_upwards [hn i hi] with x hx
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)⟩

theorem discrete_derivative (a : Slots (U.powersetCard b) p A) (L : List ℕ)
    (hl : ∀ i ∈ L, i ∈ U) :
    observable (slotMeasure N) U (zeroWeight (slotResidual A)) L = hard U b p L ∧
    Tendsto (fun t : ℝ => observable (slotMeasure N) U
      (fun i j => Real.exp (-t * slotResidual A i j)) L) atTop (𝓝 (hard U b p L)) := by
  let : NeZero N := ⟨a.size.ne'⟩
  have hm : ∀ i ∈ U, Measurable (slotResidual A i) := fun i _ => slotResidual_measurable A i
  have he : zeroWeight (slotResidual A) = w A := by
    funext i x
    exact (w_eq_hard_indicator A i x).symm
  have hd : observable (slotMeasure N) U (zeroWeight (slotResidual A)) L = hard U b p L := by
    rw [derivative_formula _ _ _ (admissible_zero _ _ hm) L hl, he]
    exact a.integral_w_prod L
  refine ⟨hd, ?_⟩
  rw [← hd]
  exact observable_limit _ _ hm (fun i _ => Eventually.of_forall (slotResidual_nonneg A i)) L hl

def Excludes (d : ℕ) (V : ℕ → Point d → ℝ) (S : Labels) :=
  ∀ x ∈ cube d, ∃ i ∈ S, 0 < V i x

def CubeShortest (U : Labels) (d : ℕ) (V : ℕ → Point d → ℝ) (n : ℕ) :=
  (∃ S ⊆ U, S.card = n ∧ Excludes d V S) ∧
  ∀ S ⊆ U, Excludes d V S → n ≤ S.card

def plateMass (N : ℕ) (y : ℝ) := (rho N * N) * y

theorem hard_plateau (c : Fin d) (a : Slots (U.powersetCard b) p A)
    (L : List ℕ) (hne : L ≠ []) :
    moment (uniformCube d) (zeroWeight (residual c A)) L = plateMass N (hard U b p L) := by
  have hl : L.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  have eq : ∀ i x, residual c A i x = 0 ↔ viol c A i x = 0 := by
    intro i x
    rw [← one_sub_exp_neg_residual, sub_eq_zero, eq_comm (a := (1:ℝ)), Real.exp_eq_one_iff, neg_eq_zero]
  unfold moment zeroWeight plateMass
  rw [← integral_zero_indicator_eq]
  simp only [eq]
  rw [integral_viol_hard c A _ hl, a.hard_sum, mul_assoc]

structure Realizes (U : Labels) (b : ℕ) (p : Law) (n : ℕ) (c : Fin d)
    (A : Fin N → Labels) : Prop where
  cont : ∀ i, Continuous (residual c A i)
  nonneg : ∀ i x, 0 ≤ residual c A i x
  link : ∀ i x, 1 - Real.exp (-residual c A i x) = viol c A i x
  lip : ∀ i, LipschitzWith 1 (viol c A i)
  bounds : ∀ i x, viol c A i x ∈ Set.Icc (0:ℝ) (rho N)
  mean : ∀ x, ∑ i ∈ U, viol c A i x = (U.card : ℝ) * (rho N / 2)
  cover : ∀ S, Hits U b p S ↔ Excludes d (viol c A) S
  margin : ∀ S, Excludes d (viol c A) S → ∀ x ∈ cube d, ∃ i ∈ S, rho N/2 ≤ viol c A i x
  shortest : CubeShortest U d (viol c A) n
  hard_value : ∀ L : List ℕ, L ≠ [] → (∀ i ∈ L, i ∈ U) →
    observable (uniformCube d) U (zeroWeight (residual c A)) L = plateMass N (hard U b p L)
  soft_limit : ∀ L : List ℕ, (∀ i ∈ L, i ∈ U) →
    Tendsto (fun t : ℝ => observable (uniformCube d) U (heat c A (fun _ => t)) L)
      atTop (𝓝 (observable (uniformCube d) U (zeroWeight (residual c A)) L))

theorem realize_slots (c : Fin d) (hu : U.card = 2*b) (a : Slots (U.powersetCard b) p A)
    (hp : IsLaw (U.powersetCard b) p) {n : ℕ} (hs : Shortest U b p n) :
    Realizes U b p n c A := by
  have hh (S) : Hits U b p S ↔ Excludes d (viol c A) S :=
    (a.hits_iff hp S).trans (viol_excludes_iff c A S a.size)
  have hm : ∀ i ∈ U, Measurable (residual c A i) :=
    fun i _ => (continuous_residual c A i).measurable
  refine ⟨continuous_residual c A,residual_nonneg c A,one_sub_exp_neg_residual c A,
    viol_lipschitz c A,fun i x => ⟨viol_nonneg c A i x,viol_le_rho c A i x⟩,
    viol_sum c A hu a.mem,hh,?_,?_,?_,?_⟩
  · intro S he
    exact (viol_cover_iff c A S a.size).mp ((viol_excludes_iff c A S a.size).mpr he)
  · obtain ⟨⟨S,hS,hn,hit⟩,lo⟩ := hs
    exact ⟨⟨S,hS,hn,(hh S).mp hit⟩,fun T hT ht => lo T hT ((hh T).mpr ht)⟩
  · intro L hn hl
    rw [derivative_formula _ _ _ (admissible_zero _ _ hm) L hl]
    exact hard_plateau c a L hn
  · intro L hl
    exact observable_limit _ _ hm
      (fun i _ => Eventually.of_forall (residual_nonneg c A i)) L hl
end
end ConstrainedZeta.Hidden
