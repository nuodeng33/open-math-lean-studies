import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two limiting balances for the first direction in a common scale. Here u is the residue of the inverse quartic parameter divided by the square of the inverse auxiliary parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.Linear
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

variable {K : Type} [Field K] [CharZero K]

theorem recover {z s L a b : K}
    (hz : 3*z= -8) (hs : z*s=L) (hk : a=3*s+L) (hh : b=4*s*z+2*z*L) :
    a= -L/8 ∧ b= -4*L/3 := by
  constructor
  · linear_combination hk+(3*s*hz-9*hs)/8
  linear_combination hh+4*hs+2*L*hz/3

theorem refined {L u v f j p r a b : K}
    (hp : p= -4*L*u/3) (hj : j= -2*L)
    (hd : j-p= -8*f/3) (hv : f=64*v/9)
    (hr : r=L*u/8+(-10*f+80*v-2*j-p)/6-3*L/8-L)
    (ha : a= -7*L*u/3+L/3)
    (hb : b=(8*u-8/3)*L)
    (split : (b=0 ∧ a=16*r/3) ∨ (v=0 ∧ ∃ c : K,
      r=9*b/64-c ∧ a=16*r/3+b/3-4*c/3)) : L=0 := by
  by_contra nl
  have ff : f=3*L/4-L*u/2 := by linear_combination 3*(hd-hj+hp)/8
  have vv : v=9*f/64 := by linear_combination -9*hv/64
  have rr : r=35*L*u/144-53*L/96 := by
    rw [vv,hp,hj,ff] at hr
    linear_combination hr
  apply nl
  rcases split with ⟨b0,e⟩|⟨v0,c,s,e⟩
  · have c : 8*u-8/3=0 := (mul_eq_zero.mp (hb.symm.trans b0)).resolve_right nl
    have d : u=1/3 := by linear_combination c/8
    rw [rr,ha,d] at e
    linear_combination 162*e/335
  have z : (3/4-u/2)*L=0 := by linear_combination hv-ff+64*v0/9
  have d : u=3/2 := by linear_combination -2*((mul_eq_zero.mp z).resolve_right nl)
  rw [rr,hb,d] at s
  rw [ha,rr,hb,d] at e
  linear_combination -18*(e-4*s/3)/59

#print axioms recover
#print axioms refined
end MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.Linear
