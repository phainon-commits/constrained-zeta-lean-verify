import Analysis.BinaryBase
import Mathlib.Data.Fintype.BigOperators

/-! Volume II B §5. The binary affine evaluation code. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Code
open Finset
noncomputable section

def affine (l : ℕ) (u : Bit × (Fin l → Bit)) (x : Fin l → Bit) : Bit :=
  u.1 + ∑ i, u.2 i * x i

private def basisPoint {l : ℕ} (i : Fin l) (j : Fin l) : Bit :=
  if j = i then 1 else 0

private theorem basis_sum {l : ℕ} (a : Fin l → Bit) (i : Fin l) :
    ∑ j, a j * basisPoint i j = a i := by
  simp [basisPoint, mul_ite]

theorem affine_binary (l : ℕ) : Binary (affine l) := by
  constructor
  · intro u v h
    have hc : u.1 = v.1 := by simpa [affine] using congrFun h 0
    apply Prod.ext hc
    funext i
    have hi : u.1 + u.2 i = v.1 + v.2 i := by
      simpa [affine, basis_sum] using congrFun h (basisPoint i)
    rw [hc] at hi
    exact add_left_cancel hi
  · intro u v x
    simp only [affine, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    exact add_add_add_comm _ _ _ _

private theorem bit_eq_one {b : Bit} (hb : b ≠ 0) : b = 1 := by
  apply ZMod.val_injective 2
  rw [ZMod.val_one_eq_one_mod]
  have hpos : b.val ≠ 0 := fun h => hb (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  have hlt := ZMod.val_lt b
  omega

private theorem point_count (l : ℕ) : Fintype.card (Fin l → Bit) = 2 ^ l := by
  rw [Fintype.card_pi_const, ZMod.card]

private theorem affine_weight_of_nonzero_coeff {l : ℕ} {u : Bit × (Fin l → Bit)}
    {i : Fin l} (hi : u.2 i ≠ 0) : weight (affine l) u = 2 ^ l / 2 := by
  let flip : (Fin l → Bit) → (Fin l → Bit) := fun x => x + basisPoint i
  have hf (x : Fin l → Bit) : affine l u (flip x) = affine l u x + u.2 i := by
    simp only [flip, affine, Pi.add_apply, mul_add, sum_add_distrib, basis_sum, add_assoc]
  have hflip (x : Fin l → Bit) : flip (flip x) = x := by
    change (x + basisPoint i) + basisPoint i = x
    have hzero : basisPoint i + basisPoint i = 0 := by
      funext j
      exact ZModModule.add_self (basisPoint i j)
    rw [add_assoc, hzero, add_zero]
  have hcard : (univ.filter fun x => affine l u x = 0).card =
      (univ.filter fun x => affine l u x ≠ 0).card := by
    refine card_bij' (fun x _ => flip x) (fun x _ => flip x) ?_ ?_
      (fun x _ => hflip x) (fun x _ => hflip x)
    · intro x hx
      have hx0 := (mem_filter.mp hx).2
      simp [hf, hx0, hi]
    · intro x hx
      have hx1 := bit_eq_one (mem_filter.mp hx).2
      simp [hf, hx1, bit_eq_one hi, ZModModule.add_self (1 : Bit)]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin l → Bit)))
    (fun x => affine l u x = 0)
  rw [hcard, card_univ, point_count] at hsum
  change weight (affine l) u + weight (affine l) u = 2 ^ l at hsum
  omega

/-- Every nonzero affine function has full or half weight, and half weight is attained
when the domain has at least one coordinate. -/
theorem affine_weight {l : ℕ} (hl : 0 < l) : MinWeight (affine l) (2 ^ l / 2) := by
  constructor
  · intro u hu
    by_cases hz : ∀ i, u.2 i = 0
    · have hc : u.1 ≠ 0 := fun h => hu (Prod.ext h (funext hz))
      have he (x : Fin l → Bit) : affine l u x = u.1 := by simp [affine, hz]
      have hw : weight (affine l) u = 2 ^ l := by
        change (univ.filter fun x => affine l u x ≠ 0).card = 2 ^ l
        simp [he, hc]
      rw [hw]
      exact Nat.div_le_self _ _
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      exact (affine_weight_of_nonzero_coeff hi).ge
  · let i : Fin l := ⟨0, hl⟩
    let u : Bit × (Fin l → Bit) := (0, basisPoint i)
    have hi : u.2 i ≠ 0 := by simp [u, basisPoint]
    refine ⟨u, ?_, affine_weight_of_nonzero_coeff hi⟩
    intro h
    exact hi (by simp [h])

end
end ConstrainedZeta.Hidden.Code