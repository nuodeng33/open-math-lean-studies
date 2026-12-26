module

public import AQuadric.Rows
public import AQuadric.Cross
public import Mathlib.Tactic.ComputeDegree

/-! A-QUADRIC-INFINITY. The truncated divisors and actual polynomial registers, with the low rows cleared. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

def maskD (p : 𝕜[X]) :=
  C (p.coeff 12)*X^12 + C (p.coeff 10)*X^10 + C (p.coeff 9)*X^9 +
  C (p.coeff 8)*X^8 + C (p.coeff 7)*X^7 + C (p.coeff 6)*X^6 +
  C (p.coeff 5)*X^5 + C (p.coeff 3)*X^3

def maskZ (p : 𝕜[X]) :=
  C (p.coeff 8)*X^8 + C (p.coeff 6)*X^6 + C (p.coeff 5)*X^5 + C (p.coeff 3)*X^3

def registerF :=
  C d.F12*X^12 + C d.F10*X^10 + C d.F9*X^9 + C (d.F8 x)*X^8 +
  C d.F7*X^7 + C (d.F6 x)*X^6 + C (d.F5 x)*X^5 + C (d.F3 x)*X^3

def registerJ :=
  C d.J8*X^8 + C d.J6*X^6 + C d.J5*X^5 + C (d.J4 x)*X^4 +
  C d.J3*X^3 + C (d.J2 x)*X^2 + C (d.J1 x)*X^1 + C (d.J0 x)*X^0

def registerQ := C x.g*X^4 + C (d.Q2 x)*X^2 + C (d.Q1 x)*X^1

theorem registerF_eq :
    d.registerF x =
      C d.κ * maskD (d.target /ₘ d.four) - C x.l * maskZ (d.target /ₘ d.four^2) +
      C x.u*X^6 + C x.w*X^5 + C (d.L x.l + d.b*x.u + d.a*x.w)*X^3 := by
  rw [d.powers.1,←DQ,maskD,maskZ,d.DQ12,d.DQ10,d.DQ9,d.DQ8,d.DQ7,d.DQ6,d.DQ5,d.DQ3,
    d.ZQ8,d.ZQ6,d.ZQ5,d.ZQ3]
  simp only [registerF,F12,F10,F9,F8,F7,F6,F5,F3,map_mul,map_add,map_sub,map_one]
  ring

lemma coeff_term (p : 𝕜[X]) (a : 𝕜) (j n : ℕ) :
    (p*(C a*X^j)).coeff n = a * if j ≤ n then p.coeff (n-j) else 0 := by
  rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow']

lemma F_bound : (d.registerF x).natDegree ≤ 12 := by
  unfold registerF
  compute_degree!

lemma J_bound : (d.registerJ x).natDegree ≤ 8 := by
  unfold registerJ
  compute_degree!

end Input

end
end MultiplicationBudget.AQuadric
