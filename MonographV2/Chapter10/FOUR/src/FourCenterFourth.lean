import FourCenterThird
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1000000

def residual3 (p : Six) : Free4 :=
  ![p 4*p 5,
    p 4*(p 1/2-p 3)+p 5*(p 1/2+p 3),
    p 4*(p 0/2-p 2)+p 5*(p 0/2+p 2),p 4+p 5]

-- triangular lower-row coordinate basis change (no degree-eight coefficient).
def lower4Center (c : Six) (r : Free4) : Free4 :=
  ![r 0-c 0*r 1+r 2*g1Coeff c 0+r 3*g2Coeff c 0,
    r 1+r 2*g1Coeff c 1+r 3*g2Coeff c 1,
    r 2+r 3*g2Coeff c 2,r 3]
def lower4Uncenter (c : Six) (u : Free4) : Free4 :=
  let l3 := u 3
  let l2 := u 2-l3*g2Coeff c 2
  let l1 := u 1-l2*g1Coeff c 1-l3*g2Coeff c 1
  ![u 0+c 0*l1-l2*g1Coeff c 0-l3*g2Coeff c 0,l1,l2,l3]

theorem lower4_left (c : Six) (r : Free4) : lower4Uncenter c (lower4Center c r)=r := by
  funext i; fin_cases i <;> simp [lower4Center,lower4Uncenter] <;> ring
theorem lower4_right (c : Six) (u : Free4) : lower4Center c (lower4Uncenter c u)=u := by
  funext i; fin_cases i <;> simp [lower4Center,lower4Uncenter] <;> ring

theorem lower4_identity (c : Six) (r : Free4) :
    C (r 0)+C (r 1)*X+C (r 2)*g1Centered c+C (r 3)*g2Centered c =
      freePoly (X+C (c 0)) (lower4Center c r) := by
  apply Polynomial.funext; intro x
  simp [lower4Center,g1Coeff,g2Coeff,g1Centered,g2Centered,freePoly]
  ring

def Ncore (c p : Six) : Poly :=
  let Y : Poly := X+C (c 0)
  (Y^4+C (p 0/2+p 2)*Y^2+C (p 1/2+p 3)*Y)*
  (Y^4+C (p 0/2-p 2)*Y^2+C (p 1/2-p 3)*Y)

def actualG3 (c p : Six) : Poly :=
  let Y : Poly := X+C (c 0)
  (Y^4+C (p 0/2+p 2)*Y^2+C (p 1/2+p 3)*Y+C (p 4))*
  (Y^4+C (p 0/2-p 2)*Y^2+C (p 1/2-p 3)*Y+C (p 5))

theorem g3_residual (c p : Six) :
    actualG3 c p=Ncore c p+freePoly (X+C (c 0)) (residual3 p) := by
  apply Polynomial.funext; intro x
  simp [actualG3,Ncore,freePoly,residual3]
  ring

def fourthRowCenter (c p : Six) (r : Free4) : Free4 :=
  lower4Center c r + residual3 p
def fourthRowUncenter (c p : Six) (u : Free4) : Free4 :=
  lower4Uncenter c (u-residual3 p)

theorem fourthRow_left (c p : Six) (r : Free4) :
    fourthRowUncenter c p (fourthRowCenter c p r)=r := by
  simp [fourthRowCenter,fourthRowUncenter,lower4_left]
theorem fourthRow_right (c p : Six) (r : Free4) :
    fourthRowCenter c p (fourthRowUncenter c p r)=r := by
  simp [fourthRowCenter,fourthRowUncenter,lower4_right]

theorem freePoly_add (Y : Poly) (u v : Free4) :
    freePoly Y (u+v)=freePoly Y u+freePoly Y v := by
  simp [freePoly, map_add]
  ring

theorem fourth_row_identity (c p : Six) (r : Free4) :
    actualG3 c p + (C (r 0)+C (r 1)*X+C (r 2)*g1Centered c+C (r 3)*g2Centered c)
      = Ncore c p+freePoly (X+C (c 0)) (fourthRowCenter c p r) := by
  rw [g3_residual,lower4_identity,fourthRowCenter,freePoly_add]
  ring

-- Split centered rows N + U ± (D+d) into their mean and difference.
def fourthU (l r : Free4) : Free4 := fun i => (l i+r i)/2
def fourthD (p : Six) (l r : Free4) : Free4 :=
  let e := (l 3-r 3)/2
  ![(l 0-r 0)/2,(l 1-r 1)/2-e*p 1/2,(l 2-r 2)/2-e*p 0/2,e]
def fourthDInverse (p : Six) (d : Free4) : Free4 :=
  ![d 0,d 1+d 3*p 1/2,d 2+d 3*p 0/2,d 3]

theorem fourthPair_left (p : Six) (l r : Free4) :
    fourthU l r+fourthDInverse p (fourthD p l r)=l ∧
    fourthU l r-fourthDInverse p (fourthD p l r)=r := by
  constructor <;> funext i <;> fin_cases i <;> simp [fourthU,fourthD,fourthDInverse] <;> ring

theorem fourthPair_right (p : Six) (u d : Free4) :
    fourthU (u+fourthDInverse p d) (u-fourthDInverse p d)=u ∧
    fourthD p (u+fourthDInverse p d) (u-fourthDInverse p d)=d := by
  constructor <;> funext i <;> fin_cases i <;> simp [fourthU,fourthD,fourthDInverse]

-- normalized readout row g4+c*g3+lower4; move residual3 into P_*.
def readoutCenter (c p : Six) (cc : ℝ) (r : Free4) : Free4 :=
  lower4Center c r + cc • residual3 p
def readoutUncenter (c p : Six) (cc : ℝ) (P : Free4) : Free4 :=
  lower4Uncenter c (P-cc • residual3 p)
theorem readoutLeft (c p : Six) (cc : ℝ) (r : Free4) :
    readoutUncenter c p cc (readoutCenter c p cc r)=r := by
  simp [readoutCenter,readoutUncenter,lower4_left]
theorem readoutRight (c p : Six) (cc : ℝ) (r : Free4) :
    readoutCenter c p cc (readoutUncenter c p cc r)=r := by
  simp [readoutCenter,readoutUncenter,lower4_right]

#print axioms lower4_left
#print axioms fourth_row_identity
#print axioms fourthPair_left
#print axioms fourthPair_right
#print axioms readoutLeft
#print axioms readoutRight
end
end MF01.FourBoundary
