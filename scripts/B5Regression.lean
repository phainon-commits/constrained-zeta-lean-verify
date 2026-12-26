import Analysis.B5Exact

set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B5
open Finset

example :
    support {7} (project ({0, 1} : Finset ℕ) (fun _ => 1 / 2)
      (fun i => {7, i + 8}) {7}) = {{7}} := by
  have hproj (i : ℕ) : ({7, i + 8} : Labels) ∩ {7} = {7} := by
    rw [inter_comm, singleton_inter_of_mem (by simp)]
  rw [support_project (by intro i hi; norm_num)]
  norm_num [hproj]

example :
    project ({0, 1} : Finset ℕ) (fun _ => 1 / 2)
      (fun i => {7, i + 8}) {7} {7} = 1 := by
  have hproj (i : ℕ) : ({7, i + 8} : Labels) ∩ {7} = {7} := by
    rw [inter_comm, singleton_inter_of_mem (by simp)]
  norm_num [project, hproj]

example :
    ∃ p q : Law, IsLaw ({0, 1} : Labels).powerset p ∧
      IsLaw ({0, 1} : Labels).powerset q ∧ Minimal {0, 1} p ∧
      0 < pass {0, 1} q {0, 1} ∧ Match {0, 1} 0 p q ∧
      (support {0, 1} p).card = 2 ∧ (support {0, 1} q).card = 2 := by
  obtain ⟨p, q, hp, hq, hm, ha, he, hs, ht⟩ :=
    sharp (B := {0, 1}) (S := {0}) (k := 0) (by decide) (by decide)
  refine ⟨p, q, hp, hq, hm, ha, he, hs.trans ?_, ht.trans ?_⟩ <;> decide

example :
    ∃ p q : Law, IsLaw ({0, 1, 2, 3} : Labels).powerset p ∧
      IsLaw ({0, 1, 2, 3} : Labels).powerset q ∧ Minimal {0, 1, 2, 3} p ∧
      0 < pass {0, 1, 2, 3} q {0, 1, 2, 3} ∧ Match {0, 1, 2, 3} 2 p q ∧
      (support {0, 1, 2, 3} p).card = 5 ∧ (support {0, 1, 2, 3} q).card = 5 := by
  obtain ⟨p, q, hp, hq, hm, ha, he, hs, ht⟩ :=
    sharp (B := {0, 1, 2, 3}) (S := {0, 1, 2}) (k := 2) (by decide) (by decide)
  refine ⟨p, q, hp, hq, hm, ha, he, hs.trans ?_, ht.trans ?_⟩ <;> decide


-- The two-sided equality clause must have a genuine positive-order instance.
example : ∃ (p q : Law) (S : Labels) (a : ℝ),
    Shape (range 6) S p q 3 a ∧ (support (range 6) q).card = 10 ∧
    ∀ T ⊆ S, Odd T.card → q T = 0 := by
  obtain ⟨p,q,hp,hq,hmin,hpass,hm,hc,hc'⟩ :=
    (exact_cost (range 6) 3).2 (by decide)
  obtain ⟨S,a,h⟩ := equality_structure hp hq hmin hpass hm (by decide) hc.le
  exact ⟨p,q,S,a,h,hc'.trans (by decide),h.both hc'.le⟩

example : Match fanoPoints 2 (designNu fanoPoints 3 1)
    (designMu fanoPoints fanoBlocks 3) := fano_design.match_two

example : pass fanoPoints (designMu fanoPoints fanoBlocks 3) fanoPoints = 8/15 := fano_pass

-- At order two the equality classification from order three is false.
example : ¬ ∃ S ⊆ fanoPoints, S.card = 3 ∧
    ∀ H ∈ support fanoPoints (designNu fanoPoints 3 1), H ⊆ S ∨ H.card = 1 :=
  fano_no_three_core

-- Full-order matching cannot hide a positive all-pass mass.
example {B : Labels} {p q : Law} (hp : IsLaw B.powerset p) (hq : IsLaw B.powerset q)
    (hmin : Minimal B p) (hpass : 0 < pass B q B) : ¬ Match B B.card p q := by
  intro h
  exact (Nat.not_succ_le_self _) (lower hp hq hmin hpass h).1

end ConstrainedZeta.Hidden.B5
