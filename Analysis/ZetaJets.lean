import Analysis.ZetaDerivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine iterated coordinate derivatives, including repeated labels.
A matching jet carries witnesses to existence on the open coefficient domain. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open Filter MeasureTheory
open scoped Topology
noncomputable section
abbrev Coeff := ℕ → ℝ
abbrev Scalar := Coeff → ℝ

def Inside (U : Finset ℕ) (u : Coeff) := ∑ j ∈ U, |u j| < 1

def Part (U : Finset ℕ) (i : ℕ) (f g : Scalar) :=
  ∀ u, Inside U u → HasDerivAt (fun t => f (shift u i t)) (g u) 0

def mixed : List ℕ → Scalar → Scalar
  | [], f => f
  | i::L, f => mixed L (fun u => deriv (fun t => f (shift u i t)) 0)

def Same (U : Finset ℕ) : ℕ → Scalar → Scalar → Prop
  | 0, f, g => f 0 = g 0
  | k+1, f, g => Same U k f g ∧ ∀ i ∈ U, ∃ df dg,
      Part U i f df ∧ Part U i g dg ∧ Same U k df dg

variable {U : Finset ℕ} {i k : ℕ} {f g a b : Scalar}

theorem Same.val (h : Same U k f g) : f 0 = g 0 := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

theorem Part.congr (h : Part U i f a) (he : ∀ u, Inside U u → g u = f u) :
    Part U i g a := by
  intro u hu
  apply (h u hu).congr_of_eventuallyEq
  have hc : Continuous (fun t => ∑ j ∈ U, |shift u i t j|) := by
    apply continuous_finsetSum
    intro j _
    by_cases hj : j = i <;> simp [shift,hj] <;> fun_prop
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), Inside U (shift u i t) :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [Inside] using hu))
  exact ht.mono fun _ hx => he _ hx

theorem Same.mixed_eq (h : Same U k f g) (L : List ℕ) (hl : L.length ≤ k)
    (hs : ∀ j ∈ L, j ∈ U) : mixed L f 0 = mixed L g 0 := by
  suffices aux : ∀ (r s : Scalar), (∀ u, Inside U u → r u = f u) →
      (∀ u, Inside U u → s u = g u) → mixed L r 0 = mixed L s 0 from
    aux f g (by intros; rfl) (by intros; rfl)
  induction L generalizing k f g with
  | nil =>
    intro r s hr hs'
    have hz : Inside U 0 := by simp [Inside]
    exact (hr _ hz).trans (h.val.trans (hs' _ hz).symm)
  | cons j L ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      obtain ⟨df,dg,hf,hg,q⟩ := h.2 j (hs j (by simp))
      intro r s hr ht
      simp only [mixed]
      exact ih q (by simpa using hl) (fun i hi => hs i (by simp [hi])) _ _
        (fun u hu => (hf.congr hr u hu).deriv) (fun u hu => (hg.congr ht u hu).deriv)

theorem Same.add (h : Same U k f g) (q : Same U k a b) :
    Same U k (fun u => f u + a u) (fun u => g u + b u) := by
  induction k generalizing f g a b with
  | zero => exact congrArg₂ (· + ·) h.val q.val
  | succ k ih =>
    refine ⟨ih h.1 q.1, ?_⟩
    intro j hj
    obtain ⟨df,dg,hf,hg,e⟩ := h.2 j hj
    obtain ⟨da,db,ha,hb,r⟩ := q.2 j hj
    exact ⟨_,_,fun u hu => (hf u hu).add (ha u hu),fun u hu => (hg u hu).add (hb u hu),ih e r⟩

theorem Same.mul (h : Same U k f g) (q : Same U k a b) :
    Same U k (fun u => f u * a u) (fun u => g u * b u) := by
  induction k generalizing f g a b with
  | zero => exact congrArg₂ (· * ·) h.val q.val
  | succ k ih =>
    refine ⟨ih h.1 q.1, ?_⟩
    intro j hj
    obtain ⟨df,dg,hf,hg,e⟩ := h.2 j hj
    obtain ⟨da,db,ha,hb,r⟩ := q.2 j hj
    refine ⟨_,_,?_,?_,(ih e q.1).add (ih h.1 r)⟩
    · intro u hu
      have v := (hf u hu).mul (ha u hu)
      simp only [shift_zero] at v
      exact v
    · intro u hu
      have v := (hg u hu).mul (hb u hu)
      simp only [shift_zero] at v
      exact v

theorem Same.exp (h : Same U k f g) :
    Same U k (fun u => Real.exp (f u)) (fun u => Real.exp (g u)) := by
  induction k generalizing f g with
  | zero => exact congrArg Real.exp h.val
  | succ k ih =>
    refine ⟨ih h.1, ?_⟩
    intro j hj
    obtain ⟨df,dg,hf,hg,e⟩ := h.2 j hj
    refine ⟨_,_,?_,?_,(ih h.1).mul e⟩
    · intro u hu
      simpa using (hf u hu).exp
    · intro u hu
      simpa using (hg u hu).exp

theorem mixed_chain (J : List ℕ → Scalar)
    (h : ∀ S, (∀ j ∈ S, j ∈ U) → ∀ i ∈ U, Part U i (J S) (J (i::S)))
    (L : List ℕ) (hl : ∀ j ∈ L, j ∈ U)
    (S : List ℕ) (hs : ∀ j ∈ S, j ∈ U)
    (f : Scalar) (hf : ∀ u, Inside U u → f u = J S u) (u : Coeff) (hu : Inside U u) :
    mixed L f u = J (L.reverse ++ S) u := by
  induction L generalizing S f with
  | nil => exact hf u hu
  | cons j L ih =>
    have hj := hl j (by simp)
    have p := (h S hs j hj).congr hf
    rw [mixed,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (fun i hi => hl i (by simp [hi])) (j::S) (by simp only [List.forall_mem_cons]; exact ⟨hj,hs⟩)
      _ (fun v hv => (p v hv).deriv)

end
end ConstrainedZeta.Hidden
