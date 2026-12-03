import Mathlib.Tactic
namespace MF25.QuarticCrossingCore
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem root_gives_nonsquare (r : K) (h : 5*r^2-6*r+3=0) :
    (5*r-3)^2= -6 := by linear_combination 5*h

theorem zero_angle (u v : K) (nine : 7*v/2+2/3=0) (eleven : 2*u*v=0)
    (three : 6*u*v+2*(u+v)/3=0) : False := by
  have hv : v = -4/21 := by linear_combination (2/7:K)*nine
  rw [hv] at eleven three
  have hu : u=0 := by linear_combination (-21/8:K)*eleven
  rw [hu] at three
  norm_num at three

#print axioms root_gives_nonsquare
#print axioms zero_angle
end MF25.QuarticCrossingCore
