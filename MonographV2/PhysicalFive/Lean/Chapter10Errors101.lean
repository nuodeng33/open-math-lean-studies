import Chapter10Lower101

/-! The actual error matrix and the solution with its line and pivot. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
set_option linter.style.longLine false

def scalar101 (α lam e v Y z : J) : J :=
 let h : J := -1/3
 let j : J := -671/516
 let m : J := -783751277/183184128
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let jv := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*(sq Y)-2*z*Y*D+v*(1-(sq z)*D))/4
 let ph3 := 1-2*v-jv
 let ph2 := -K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-jv-h*ph3
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*(sq j)-j-x
 let cross (p q r s : J) := (p*s+r*q-2*x*p*r-2*v*q*s)/D
 ph3*e+ph2*(1+7*lam/3)+α*cross c0 c1 d0 d1+lam*cross c0 c1 c0 c1
def readout (a l e : K) (v : J) :=
  scalar101 ⟨a,0⟩ ⟨l,0⟩ ⟨e,0⟩ v (argY v) (argZ v)

def error (a l e v : K) :=
  let h := readout a l e ⟨0,1⟩
  (readout a l e ⟨v,0⟩).val - (h.val + v*h.d)

def row (v : K) : K × K × K :=
  let b := error 0 0 0 v
  (error 1 0 0 v - b, error 0 1 0 v - b, error 0 0 1 v - b)

def det3 (x y z : K × K × K) :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1) +
    x.2.2*(y.1*z.2.1-y.2.1*z.1)

theorem row27 : row 27 = (64,72,89) := by decide +kernel
theorem row66 : row 66 = (26,18,2) := by decide +kernel
theorem row25 : row 25 = (37,91,74) := by decide +kernel
theorem error_det : det3 (row 27) (row 66) (row 25) = 93 := by
  rw [row27,row66,row25]
  decide +kernel

theorem solves :
    error 10 10 52 27 = 0 ∧ error 10 10 52 66 = 0 ∧ error 10 10 52 25 = 0 ∧
    readout 10 10 52 ⟨0,1⟩ = ⟨24,52⟩ ∧ (1 + (77/9)*10:K) = 8 := by
  decide +kernel

#print axioms error_det
#print axioms solves
end StructureCompetition.Physical45.CompensationRoots.Check101
