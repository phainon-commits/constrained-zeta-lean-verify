import Analysis.B6Limits
import Analysis.BinaryExact

set_option autoImplicit false
namespace ConstrainedZeta.Hidden
open B5 B6 Code Finset

private theorem pair_orders : Orders {1,2} (range 4).card 2 1 := by
  rw [card_range]
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro r hr h
  simp at hr
  rcases hr with rfl|rfl
  · exact le_rfl
  · omega

example : coeff 4 2 1 = 14 := by norm_num [coeff,slope]

example : coeff 4 4 2 = 1 := by norm_num [coeff,slope]

-- The order next to the maximum need not minimize the bound.
example : slope 4 2 < slope 4 3 := by norm_num [slope]

-- The endpoint of the positivity budget, including the two opposite errors.
example : ∃ q : Law, IsLaw (range 4).powerset q ∧
    closeEach (range 4) (flat (range 4)) q {1,2} (1/32) ∧
    pass (range 4) q (range 4) = 7/16 ∧
    avg (range 4) q 1 - avg (range 4) (flat (range 4)) 1 = -(1/32) ∧
    avg (range 4) q 2 - avg (range 4) (flat (range 4)) 2 = 1/32 := by
  obtain ⟨q,h⟩ := flat_attain pair_orders (by norm_num : (0:ℝ) ≤ 1/32)
    (by norm_num [perturbCost,coeff,slope])
  exact ⟨q,h.law,h.each,h.mass.trans (by norm_num [coeff,slope]),h.lower,h.upper⟩

example (q : Law) (hq : IsLaw (range 4).powerset q)
    (h : ∀ r ∈ ({1,2} : Finset ℕ), closeAvg (range 4) (flat (range 4)) q r (1/32)) :
    pass (range 4) q (range 4) ≤ 7/16 := by
  have hb := upper (flat_ref (by decide)) hq pair_orders h
  exact hb.trans (by norm_num [coeff,slope])

-- The one-order obstruction persists even under exact pointwise matching.
example : pass (range 4) (endpoints (range 4) 2) (range 4) = 1/2 ∧
    ∀ I ⊆ range 4, I.card = 2 →
      pass (range 4) (endpoints (range 4) 2) I = pass (range 4) (flat (range 4)) I := by
  obtain ⟨_,_,h,_,e⟩ := one_order (B := range 4) (k := 2) (by decide) (by decide)
  exact ⟨h.trans (by norm_num),e⟩

example (p : Law) : hardList (range 4) p [1,1] = pass (range 4) p {1} := by
  rw [hardList_pass]
  simp

example : ¬ Orders {2} 4 2 2 := fun o => (lt_irrefl _) o.lt

example : MinWeight (affine 6) 32 := affine_weight (by decide : 0 < 6)

example : Code.Shortest (Code.Hits (affine 6)) 7 ∧ Code.Shortest (Robust (affine 6)) 33 :=
  affine_64.2.2

example (σ : Equiv.Perm (Fin 6 → Bit)) (S : Finset (Fin 6 → Bit)) (hs : S.card = 3)
    (y : (Fin 6 → Bit) → Bit) :
    nonzeroCount (fun u x => affine 6 u (σ x)) S y = nonzeroCount (affine 6) S y :=
  affine_64.2.1 σ S hs.le y

example (S : Finset (Fin 6 → Bit)) (hs : S.card = 32) : ¬ Robust (affine 6) S := by
  intro h
  have := affine_64.2.2.2.2 S h
  omega

end ConstrainedZeta.Hidden
