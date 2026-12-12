import Mathlib.Tactic

namespace MF25.ACriticalPotential

variable {K : Type*} [Field K] [CharZero K]

def W (d v : K) : K := v^2 + (-2*d^2 + 10*d - 5)*v - 4*d^3 + 10*d^2 - 6*d + 1
def Wd (d v : K) : K := (-4*d + 10)*v - 12*d^2 + 20*d - 6
def Wv (d v : K) : K := 2*v - 2*d^2 + 10*d - 5

/-- Eliminating v gives a quartic and cubic with a constant Bézout combination. -/
theorem no_singular_point (d v : K) (hw : W d v = 0) (hd : Wd d v = 0)
    (hv : Wv d v = 0) : False := by
  unfold W at hw
  unfold Wd at hd
  unfold Wv at hv
  have h₁ : -21 + 76*d - 80*d^2 + 24*d^3 - 4*d^4 = 0 := by
    linear_combination 4*hw - (2*v - 2*d^2 + 10*d - 5)*hv
  have h₂ : 38 - 80*d + 36*d^2 - 8*d^3 = 0 := by
    linear_combination 2*hd - (-4*d + 10)*hv
  have h : (5432 : K) = 0 := by
    linear_combination (14878 - 7610*d + 1972*d^2)*h₁ +
      (8365 - 16351*d + 5284*d^2 - 986*d^3)*h₂
  norm_num at h

theorem axis_cubic (d : K) (hw : W d 0 = 0) : d^3 - 2*d^2 + d - 1/7 ≠ 0 := by
  intro hc
  unfold W at hw
  apply one_ne_zero (α := K)
  linear_combination (133 - 490*d + 294*d^2)*hw + 7*(132 - 364*d + 168*d^2)*hc

theorem axis_simple (d : K) (hw : W d 0 = 0) : Wd d 0 ≠ 0 := by
  intro hd
  unfold W at hw
  unfold Wd at hd
  have h : (2 : K) = 0 := by
    linear_combination (-52 + 42*d)*hw + (-9 + 29*d - 14*d^2)*hd
  exact two_ne_zero h

theorem count : (13*14*15 - (3*3*12 + 5*6) : ℕ) = 24*108 := by decide

#print axioms no_singular_point
#print axioms axis_cubic
#print axioms axis_simple
#print axioms count

end MF25.ACriticalPotential
