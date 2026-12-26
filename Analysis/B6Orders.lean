import Analysis.B6Base

/-! The extremizing pair exists for any admissible collection of orders. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.B6
open Finset
noncomputable section

variable {J : Finset ℕ} {l k j r : ℕ}

theorem orders_exist (hr : ∀ i ∈ J, 1 ≤ i ∧ i ≤ l) (hJ : 2 ≤ J.card) :
    ∃ k j, Orders J l k j := by
  have hn : J.Nonempty := card_pos.mp (by omega)
  let k := J.max' hn
  have hk : k ∈ J := max'_mem _ _
  have hm : ∀ i ∈ J, i ≤ k := fun i hi => le_max' J i hi
  have he : (J.erase k).Nonempty := card_pos.mp (by rw [card_erase_of_mem hk]; omega)
  obtain ⟨j,hj,hbest⟩ := exists_min_image (J.erase k) (slope k) he
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact ⟨k,j,hr,hk,hm,hj,lt_of_le_of_ne (hm j hj) hne,
    fun i hi hlt => hbest i (mem_erase.mpr ⟨hlt.ne,hi⟩)⟩

namespace Orders

theorem two_le (o : Orders J l k j) : 2 ≤ l := by
  have := o.lt
  have := (o.range _ o.lower).1
  have := (o.range _ o.top).2
  omega

theorem slope_pos (o : Orders J l k j) : 0 < slope k j := by
  have hj := (o.range _ o.lower).1
  have hk := (o.range _ o.top).1
  have ht : (j:ℝ) < k := by exact_mod_cast o.lt
  unfold slope
  exact div_pos (by positivity) (sub_pos.mpr ht)

theorem coeff_pos (o : Orders J l k j) : 0 < coeff l k j := by
  have hk := o.range _ o.top
  have hl := o.two_le
  have h : (k:ℝ) ≤ l := by exact_mod_cast hk.2
  have ht := hk.1
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (mul_nonneg o.slope_pos.le (by positivity)) (sub_nonneg.mpr h))

theorem perturb_pos (o : Orders J l k j) : 0 < perturbCost l k j := by
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from le_trans (by decide) o.two_le)
  exact add_pos_of_pos_of_nonneg o.coeff_pos
    (mul_nonneg (mul_nonneg o.slope_pos.le (by positivity)) (sub_nonneg.mpr hl))

theorem profile_top (o : Orders J l k j) : profile k j k = 1 := by
  have h : (0:ℝ) < k := by exact_mod_cast (o.range _ o.top).1
  simp [profile,h.ne']

private theorem low_eq (hr : 1 ≤ r) (hk : r < k) : profile k r r = -1 := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hl : (r:ℝ) < k := by exact_mod_cast hk
  have hq := hp.trans hl
  have hd := sub_pos.mpr hl
  unfold profile slope
  field_simp
  ring

theorem profile_lower (o : Orders J l k j) : profile k j j = -1 :=
  low_eq (o.range _ o.lower).1 o.lt

theorem profile_bound (o : Orders J l k j) (hr : r ∈ J) : |profile k j r| ≤ 1 := by
  rcases (o.maximal r hr).eq_or_lt with rfl|hlt
  · rw [o.profile_top,abs_one]
  have h : (r:ℝ) < k := by exact_mod_cast hlt
  have hpos := (o.range _ o.top).1
  have hh : (0:ℝ) < k := by exact_mod_cast hpos
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hd := sub_nonpos.mpr h.le
  rw [abs_le]
  constructor
  · rw [← low_eq (o.range _ hr).1 hlt]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_right (o.best _ hr hlt) hr0) hd)
  · exact le_trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg o.slope_pos.le hr0) hd))
      ((div_le_one hh).mpr h.le)

end Orders
end
end ConstrainedZeta.Hidden.B6
