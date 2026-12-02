import Mathlib.Tactic

namespace MF25.WeakQuinticAngles
variable {K : Type*} [Field K] [CharZero K]

theorem last_pair (u : K)
    (f : -298696704*u^2+128369920*u+20113665=0)
    (g : 896090112*u^2+736624896*u+56808037=0) : False := by
  have hu : u= -117149032/1121734656 := by
    linear_combination (3/1121734656:K)*f+(1/1121734656:K)*g
  rw [hu] at f
  norm_num at f

theorem infinite_constant (d z : K) (t5 : 45/16-15*z/64-3*d/2=0)
    (sg : 15/4-5*z/16-3*d=0) : z=12 ∧ d=0 := by
  constructor
  · linear_combination (-64/5:K)*t5+(32/5:K)*sg
  · linear_combination (4/3:K)*t5-sg

#print axioms last_pair
#print axioms infinite_constant
end MF25.WeakQuinticAngles
