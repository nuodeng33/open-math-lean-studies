import FourNormalizedOutput
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section
abbrev Six := Fin 6 → ℝ
-- monic operands rows: raw (c1+,c1−,l+,l−,k+,k−), where gate2 operands g1+l*x+k.
-- centered: (a,c1+,c1−,b,c2+,c2−).
def firstTwoCenter (r : Six) : Six :=
  let a := (2*(r 0+r 1)+r 2+r 3)/4
  let u := r 0-a
  let v := r 1-a
  ![a,u,v,u+v+r 2,u*v-a*r 2+r 4,u*v-a*r 3+r 5]
def firstTwoUncenter (c : Six) : Six :=
  let L := c 3-c 1-c 2
  let R := -c 3-c 1-c 2
  ![c 1+c 0,c 2+c 0,L,R,c 4-c 1*c 2+c 0*L,c 5-c 1*c 2+c 0*R]

theorem firstTwoLeft (r : Six) : firstTwoUncenter (firstTwoCenter r)=r := by
  funext i; fin_cases i <;> simp [firstTwoCenter,firstTwoUncenter] <;> ring
theorem firstTwoRight (c : Six) : firstTwoCenter (firstTwoUncenter c)=c := by
  funext i; fin_cases i <;> simp [firstTwoCenter,firstTwoUncenter] <;> ring

def firstTwoHomeo : Six ≃ₜ Six where
  toFun := firstTwoCenter
  invFun := firstTwoUncenter
  left_inv := firstTwoLeft
  right_inv := firstTwoRight
  continuous_toFun := by unfold firstTwoCenter; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by unfold firstTwoUncenter; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

def firstRegister (r : Six) : Poly := (X+C (r 0))*(X+C (r 1))
def secondLeft (r : Six) : Poly := firstRegister r+C (r 2)*X+C (r 4)
def secondRight (r : Six) : Poly := firstRegister r+C (r 3)*X+C (r 5)

theorem firstTwo_centered_operand (r : Six) :
    let c := firstTwoCenter r
    let Y : Poly := X+C (c 0)
    firstRegister r=(Y+C (c 1))*(Y+C (c 2)) ∧
    secondLeft r = Y^2+C (c 3)*Y+C (c 4) ∧
    secondRight r = Y^2-C (c 3)*Y+C (c 5) := by
  dsimp
  constructor
  · apply Polynomial.funext; intro x; simp [firstRegister,firstTwoCenter]
  constructor
  · apply Polynomial.funext; intro x; simp [secondLeft, firstRegister,firstTwoCenter]; ring
  · apply Polynomial.funext; intro x; simp [secondRight,firstRegister,firstTwoCenter]; ring

#print axioms firstTwoHomeo
#print axioms firstTwo_centered_operand
end
end MF01.FourBoundary
