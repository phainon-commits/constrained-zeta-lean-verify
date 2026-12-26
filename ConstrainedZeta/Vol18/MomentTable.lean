import Std

namespace MomentTable

-- The argument r represents M_l. Negative shifts already include
-- the falling factorial in l, so no division by l or nearby values occurs.
def up1 (l r : Rat) := 1 - (l + 1) * r
def up2 (l r : Rat) := 1 - (l + 2) * up1 l r
def up3 (l r : Rat) := 1 - (l + 3) * up2 l r
def down1 (_ r : Rat) := 1 - r
def down2 (l r : Rat) := l - down1 l r
def down3 (l r : Rat) := l * (l - 1) - down2 l r

-- Expand w^q = (1 - (1 - w))^q in each case.
def c00 (l : Rat) := l - l
def c01 (l : Rat) := -up1 l 0
def c02 (l : Rat) := -2 * up1 l 0 + up2 l 0
def c03 (l : Rat) := -3 * up1 l 0 + 3 * up2 l 0 - up3 l 0
def c10 (l : Rat) := down1 l 0
def c11 (l : Rat) := down1 l 0
def c12 (l : Rat) := down1 l 0 + l * up1 l 0
def c20 (l : Rat) := down2 l 0
def c21 (l : Rat) := down2 l 0 - (l - 1) * down1 l 0
def c30 (l : Rat) := down3 l 0

theorem all_constant_cells (l : Rat) :
    c00 l = 0 ∧ c01 l = -1 ∧ c02 l = -l - 3 ∧ c03 l = -l*l - 7*l - 10 ∧
    c10 l = 1 ∧ c11 l = 1 ∧ c12 l = 1 + l ∧
    c20 l = l - 1 ∧ c21 l = 0 ∧ c30 l = (l - 1)^2 := by
  simp only [c00, c01, c02, c03, c10, c11, c12, c20, c21, c30,
    up1, up2, up3, down1, down2, down3]
  repeat' apply And.intro
  all_goals grind

def w1 (s : Rat) := s - 1 / 2
def w2 (s a : Rat) := 1 / 3 - s + 2*a - s*s
def w3 (s a c : Rat) :=
  -1/4 + s - 3*(a - s*s/2) + 3*(c - s*a + s^3/3)
def pref1 (s : Rat) := 1 - s
def pref2 (s a : Rat) := s*s - a

def raw1 (l s : Rat) := w1 s * c10 l + s * c01 l

def core2 (l s a : Rat) :=
  w2 s a * c10 l + (w1 s)^2 / 2 * c20 l +
    s * w1 s * c11 l + a / 2 * c02 l

def raw2 (l s a : Rat) := core2 l s a + pref1 s * raw1 l s

def raw3 (l s a c : Rat) :=
  w3 s a c * c10 l + w1 s * w2 s a * c20 l + (w1 s)^3 / 6 * c30 l +
    s * w2 s a * c11 l + s * (w1 s)^2 / 2 * c21 l + a * w1 s / 2 * c12 l +
    c / 6 * c03 l + pref1 s * core2 l s a + pref2 s a * raw1 l s

-- These transformations apply the leading minus sign and (1-t)^2.
def normalized1 (l s a : Rat) := -raw2 l s a + 2 * raw1 l s
def normalized2 (l s a c : Rat) := -raw3 l s a c + 2 * raw2 l s a - raw1 l s

theorem raw_first_band_linear (s a : Rat) :
    (normalized1 2 s a - normalized1 0 s a) / 2 = (a - (w1 s)^2) / 2 := by
  simp only [normalized1, raw2, core2, raw1, pref1, w1, w2, c10, c20, c11, c02, c01,
    down1, down2, up1, up2]
  grind [Rat.div_def]

theorem raw_second_band_linear (s a c : Rat) :
    (normalized2 2 s a c - normalized2 0 s a c) / 2 =
      3*c/2 - w1 s * w2 s a - a*w1 s/2 - (1+s)*(a-(w1 s)^2)/2 := by
  simp only [normalized2, raw3, raw2, core2, raw1, pref1, pref2, w1, w2, w3,
    c10, c20, c30, c11, c21, c12, c03, c02, c01, down1, down2, down3, up1, up2, up3]
  grind [Rat.div_def]

theorem fixed_phase_polynomial (s v : Rat) :
    let a := s*s+v
    let c := (s-3)*a+(s-2)*s
    3*c/2-w1 s*w2 s a-a*w1 s/2-(1+s)*(a-(w1 s)^2)/2 =
      -(3*s/2+15/4)*v-7*s*s/4-101*s/24+7/24 := by
  dsimp [w1, w2]
  grind [Rat.div_def]

-- l = 1 is the logarithmic direction with M_1 = 0.
-- Its t^3 and t^4 terms, normalized by (1-t)^2, agree with the
-- separate exact-root calculation.
theorem log_direction_columns (s a c : Rat) :
    normalized1 1 s a = s - 5/6 ∧
    normalized2 1 s a c = -1/12 - 3*s/2 + 3*a - 3*s*s/2 + 1/6 := by
  simp only [normalized1, normalized2, raw3, raw2, core2, raw1, pref1, pref2, w1, w2, w3,
    c10, c20, c30, c11, c21, c12, c03, c02, c01, down1, down2, down3, up1, up2, up3]
  constructor <;> grind [Rat.div_def]

theorem stationary_coefficient (v d k : Rat) :
    (-(3/2) * (v+d) - 7/2) - (v-d) + k/2 - (1+3*(d+1)/2) =
      -(5/2)*v-2*d-6+k/2 := by
  grind [Rat.div_def]

-- In the independent exact-root formula b(t - log b + t^2(log A)'),
-- the coefficients of t^2, t^3 and t^4 after multiplication by b are:
def exactRoot2 (s : Rat) := -w1 s + s
def exactRoot3 (s a : Rat) := -w2 s a + 2*(a-s*s/2) + exactRoot2 s
def exactRoot4 (s a c : Rat) :=
  -w3 s a c + 3*(c-s*a+s^3/3) + (-w2 s a + 2*(a-s*s/2)) + s*exactRoot2 s

theorem exact_root_matches_moments (s a c : Rat) :
    -raw1 1 s = exactRoot2 s ∧ -raw2 1 s a = exactRoot3 s a ∧
    -raw3 1 s a c = exactRoot4 s a c := by
  simp only [exactRoot2, exactRoot3, exactRoot4, raw3, raw2, core2, raw1, pref1, pref2,
    w1, w2, w3, c10, c20, c30, c11, c21, c12, c03, c02, c01,
    down1, down2, down3, up1, up2, up3]
  repeat' apply And.intro
  all_goals grind [Rat.div_def]

/-- Cross-multiplying the phase interval gives T_1(0)=1 and the
formula for T_2(0). The exact equalities are also valid at zero interval. -/
theorem log_width_divided_difference (s dt v dv c₁ c₂ : Rat) :
    normalized1 1 (s+dt) ((s+dt)^2+v+dv) - normalized1 1 s (s*s+v) = dt ∧
    normalized2 1 (s+dt) ((s+dt)^2+v+dv) c₂ - normalized2 1 s (s*s+v) c₁ =
      dt * (-3/2 + 3*(2*s+dt)/2) + 3*dv := by
  have left := log_direction_columns s (s*s+v) c₁
  have right := log_direction_columns (s+dt) ((s+dt)^2+v+dv) c₂
  rcases left with ⟨left1, left2⟩
  rcases right with ⟨right1, right2⟩
  rw [left1, left2, right1, right2]
  constructor <;> grind [Rat.div_def]
theorem raw_second_band_quadratic (s a c : Rat) :
    (normalized2 3 s a c - 2 * normalized2 2 s a c + normalized2 1 s a c) / 2 =
      (c - (w1 s)^3) / 6 := by
  simp only [normalized2, raw3, raw2, core2, raw1, pref1, pref2, w1, w2, w3,
    c10, c20, c30, c11, c21, c12, c03, c02, c01, down1, down2, down3, up1, up2, up3]
  grind [Rat.div_def]

theorem raw_quadratic_phase_polynomial (s v : Rat) :
    let a := s*s+v
    let c := (s-3)*a+(s-2)*s
    (c - (w1 s)^3) / 6 = ((s-3)*v-s*s/2-11*s/4+1/8)/6 := by
  dsimp [w1]
  grind [Rat.div_def]

theorem stationary_quadratic (v d : Rat) :
    (v+d-1)/6-(d+1)/2 = (v-2*d-4)/6 := by
  grind [Rat.div_def]
#print axioms all_constant_cells
#print axioms raw_first_band_linear
#print axioms raw_second_band_linear
#print axioms fixed_phase_polynomial
#print axioms log_direction_columns
#print axioms stationary_coefficient

#print axioms exact_root_matches_moments
#print axioms log_width_divided_difference

#print axioms raw_second_band_quadratic
#print axioms raw_quadratic_phase_polynomial
#print axioms stationary_quadratic

end MomentTable


