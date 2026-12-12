import Mathlib.Tactic.LinearCombination

namespace MF25.ReflectionFreeFirst

variable {F : Type*} [Field F] [CharZero F]

theorem first_limit {L Y : F} (hy : Y = (-407/864)*L)
    (he : (16/3)*Y = (-4/9)*L) : L = 0 := by
  linear_combination (864*hy - 162*he)/335

theorem second_limit {L A B C : F} (ha : A = (-1/8)*L) (hb : B = (56/9)*L)
    (hc : A = (9/64)*B - C) (he : (16/3)*A + B/3 - 4*C/3 = (-19/9)*L) :
    L = 0 := by
  linear_combination (27/59)*(he + 4*hc/3 - 20*ha/3 - 7*hb/48)

theorem recover_constants {z s L K H : F}
    (hz : 3*z = -8) (hs : z*s = L) (hk : K = 3*s + L) (hh : H = 4*s*z + 2*z*L) :
    K = -L/8 ∧ H = -4*L/3 := by
  constructor
  · linear_combination hk + (3*s*hz - 9*hs)/8
  · linear_combination hh + 4*hs + 2*L*hz/3

#print axioms first_limit
#print axioms second_limit
#print axioms recover_constants

end MF25.ReflectionFreeFirst
