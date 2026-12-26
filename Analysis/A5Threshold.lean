import Analysis.EndpointFinite

/-! Volume II A5. The unique threshold for the one-dimensional numerical criterion. -/
set_option autoImplicit false
namespace ConstrainedZeta.Hidden.Endpoint
open Finset
noncomputable section
variable {k : ℕ} {x y L : ℝ}

/-- Positive series after dropping the constant term and scaling by the gap. -/
def a5Excess (k : ℕ) (x : ℝ) : ℝ :=
  x * ∑ j ∈ range k, coef k (j+1) / ((1+(j+1)).choose (j+1) : ℝ) *
    (x / (1-x))^(j+1)

theorem a5Excess_eq (hk : 0 < k) (hL : 0 < L) (x : ℝ) :
    2 * L * (J k 1 L x - x/L) = a5Excess k x := by
  unfold J series a5Excess
  rw [sum_range_succ', coef_zero hk]
  simp only [pow_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, div_one, mul_one]
  field_simp
  ring

theorem a5_root_iff (hk : 0 < k) (hL : 0 < L) (x : ℝ) :
    J k 1 L x = 1 - (1-x)/L ↔ a5Excess k x = 2 * (L-1) := by
  rw [← a5Excess_eq hk hL]
  field_simp
  constructor <;> intro h <;> linarith

theorem a5_bound_iff (hk : 0 < k) (hL : 0 < L) (x : ℝ) :
    J k 1 L x ≤ 1 - (1-x)/L ↔ a5Excess k x ≤ 2 * (L-1) := by
  rw [← a5Excess_eq hk hL]
  field_simp
  constructor <;> intro h <;> linarith

private theorem first_pos (hk : 0 < k) : 0 < coef k 1 / (2:ℝ) := by
  have : 0 < (k + 1).choose (2 * 1) := Nat.choose_pos (by omega)
  unfold coef
  positivity

private theorem first_le (hk : 0 < k) (hx : 0 ≤ x) (hx1 : x < 1) :
    coef k 1 / 2 * (x / (1-x)) ≤
    ∑ j ∈ range k, coef k (j+1) / ((1+(j+1)).choose (j+1) : ℝ) *
      (x / (1-x))^(j+1) := by
  have hr := div_nonneg hx (sub_nonneg.mpr hx1.le)
  have h := Finset.single_le_sum (f := fun j : ℕ =>
    coef k (j+1) / ((1+(j+1)).choose (j+1) : ℝ) * (x / (1-x))^(j+1))
    (fun j _ => mul_nonneg (div_nonneg (coef_nonneg _ _) (by positivity)) (pow_nonneg hr _))
    (mem_range.mpr hk)
  norm_num [show Nat.choose 2 1 = 2 by decide] at h
  exact h

theorem a5Excess_strictMono (hk : 0 < k) :
    StrictMonoOn (a5Excess k) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have hra := div_nonneg ha.1 (sub_nonneg.mpr ha.2.le)
  have hrb := div_pos (ha.1.trans_lt hab) (sub_pos.mpr hb.2)
  have hrab : a / (1-a) ≤ b / (1-b) := by
    rw [div_le_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
    nlinarith
  have hpos := lt_of_lt_of_le (mul_pos (first_pos hk) hrb) (first_le hk hb.1 hb.2)
  unfold a5Excess
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hab hpos)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) ha.1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hra hrab _)
    (div_nonneg (coef_nonneg _ _) (by positivity))

theorem a5Excess_continuous (k : ℕ) :
    ContinuousOn (a5Excess k) (Set.Ico 0 1) := by
  unfold a5Excess
  refine continuousOn_id.mul (continuousOn_finsetSum _ fun i _ => ?_)
  exact continuousOn_const.mul ((continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    fun _ hx => (sub_pos.mpr hx.2).ne').pow _)

theorem a5Excess_unbounded (hk : 0 < k) {b : ℝ} (hb : 0 < b) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, b < a5Excess k x := by
  let w := coef k 1 / 2
  have hw : 0 < w := first_pos hk
  let M := 1 + 2 * b / w
  have hm : 1 < M := by
    unfold M
    exact lt_add_of_pos_right _ (by positivity)
  have hm0 : 0 < M := by linarith
  have hp : 0 < 1 + M := by positivity
  let x := M / (1 + M)
  have hx : 0 < x := div_pos hm0 hp
  have hx1 : x < 1 := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  have hhalf : (1:ℝ)/2 < x := by
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hrat : x / (1-x) = M := by
    rw [div_eq_iff (sub_pos.mpr hx1).ne']
    unfold x
    field_simp
    ring
  have hwM : 2 * b < w * M := by
    unfold M
    rw [mul_add, mul_one, mul_div_cancel₀ _ hw.ne']
    linarith
  refine ⟨x, ⟨hx, hx1⟩, lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (first_le hk hx.le hx1) hx.le)⟩
  rw [hrat]
  change b < x * (w * M)
  nlinarith


/-- Actual, unscaled excess in the manuscript. -/
theorem a5_strictMono (hk : 0 < k) (hL : 0 < L) :
    StrictMonoOn (fun x => J k 1 L x - x/L) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have h := a5Excess_strictMono hk ha hb hab
  rw [← a5Excess_eq hk hL, ← a5Excess_eq hk hL] at h
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*L)).mp h

open Filter Topology in
theorem a5_tendsto (hk : 0 < k) (hL : 0 < L) :
    Tendsto (fun x => J k 1 L x - x/L) (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨x, hx, h⟩ := a5Excess_unbounded hk
    (show 0 < max (2 * L * b) 1 from lt_max_of_lt_right zero_lt_one)
  have h' := (le_max_left _ _).trans_lt h
  rw [← a5Excess_eq hk hL] at h'
  have hb := (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*L)).mp h'
  filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
  exact hb.le.trans ((a5_strictMono hk hL) ⟨hx.1.le, hx.2⟩
    ⟨(hx.1.trans hy.1).le, hy.2⟩ hy.1).le

theorem a5Excess_exists (hk : 0 < k) {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, a5Excess k t = b := by
  obtain ⟨x,hx,hb'⟩ := a5Excess_unbounded hk hb
  have hc : ContinuousOn (a5Excess k) (Set.Icc 0 x) :=
    (a5Excess_continuous k).mono fun _ hz => ⟨hz.1, hz.2.trans_lt hx.2⟩
  have h0 : a5Excess k 0 = 0 := by simp [a5Excess]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hx.1.le hc
    (show b ∈ Set.Icc (a5Excess k 0) (a5Excess k x) from ⟨by rw [h0]; exact hb.le, hb'.le⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne (by
    intro h
    rw [← h, h0] at he
    exact hb.ne he)
  exact ⟨t, ⟨ht0, ht.2.trans_lt hx.2⟩, he⟩

/-- The A5 inequality includes the equality case. -/
theorem a5_le_iff_of_root (hk : 0 < k) (hL : 0 < L)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (he : J k 1 L y = 1 - (1-y)/L)
    (hx : x ∈ Set.Ico (0:ℝ) 1) : J k 1 L x ≤ 1 - (1-x)/L ↔ x ≤ y := by
  rw [a5_bound_iff hk hL, ← (a5_root_iff hk hL y).mp he]
  exact (a5Excess_strictMono hk).le_iff_le hx ⟨hy.1.le, hy.2⟩

theorem a5_unique_root (hk : 0 < k) (hL : 1 < L) :
    ∃! t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 ∧ J k 1 L t = 1 - (1-t)/L := by
  have hL0 : 0 < L := by linarith
  obtain ⟨t,ht,he⟩ := a5Excess_exists hk (show 0 < 2 * (L-1) by linarith)
  refine ⟨t, ⟨ht, (a5_root_iff hk hL0 t).mpr he⟩, ?_⟩
  rintro y ⟨hy,hey⟩
  exact (a5Excess_strictMono hk).injOn ⟨hy.1.le, hy.2⟩ ⟨ht.1.le, ht.2⟩
    (((a5_root_iff hk hL0 y).mp hey).trans he.symm)

theorem a5_sqrt_root :
    Real.sqrt 3 - 1 ∈ Set.Ioo (0:ℝ) 1 ∧
    J 1 1 2 (Real.sqrt 3 - 1) = 1 - (1-(Real.sqrt 3 - 1))/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have h1 : Real.sqrt 3 - 1 < 1 := by nlinarith
  refine ⟨⟨by nlinarith, h1⟩, (a5_root_iff (by decide) (by norm_num) _).mpr ?_⟩
  have hne : (1:ℝ) - (Real.sqrt 3 - 1) ≠ 0 := (sub_pos.mpr h1).ne'
  norm_num [a5Excess, coef, Nat.choose]
  field_simp
  nlinarith

theorem a5_sqrt_iff (hx : x ∈ Set.Ico (0:ℝ) 1) :
    J 1 1 2 x ≤ 1 - (1-x)/2 ↔ x ≤ Real.sqrt 3 - 1 :=
  a5_le_iff_of_root (by decide) (by norm_num) a5_sqrt_root.1 a5_sqrt_root.2 hx

end
end ConstrainedZeta.Hidden.Endpoint
