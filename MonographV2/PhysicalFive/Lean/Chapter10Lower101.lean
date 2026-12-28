import Chapter10Jet101

/-! The original reciprocal rows in the first-order algebra at the finite marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
set_option linter.style.longLine false

def den101 (v Y : J) := 2763673*Y*v+491896022*(sq v)-425396426*v-136949198
def off101 (v Y : J) := 2763673*(sq Y)+491896022*Y*v-466196548*Y+730216683*v-670336542
def arm101 (v Y : J) := -off101 v Y / den101 v Y
private def h : J := -1/3
private def j : J := -671/516
private def m : J := -783751277/183184128
private def M : J := -1/3-2*m
def rows101 (v Y z : J) : J × J :=
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let jv := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*(sq Y)-2*z*Y*D+v*(1-(sq z)*D))/4
 let arm := Y+v*z
 let ph3 := ((1)+v*((-1)-(1)))-jv
 let ph2 := ((0)+v*((0)-(0)))-K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-jv-h*ph3
 let c2 := ((2981/516)+v*((869/258)-(2981/516)))-j*ph3-ph2
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*(sq j)-j-x
 let d2 := ((6596951591/183184128)+v*((387211765/91592064)-(6596951591/183184128)))-j*c0-c1-m*ph3
 let f := c2-(1-z)*c0/2-arm*c1
 let q := d2-(1-z)*d0/2-arm*d1
 (f+2*j/M*q,q)
def argY (v : J) := 52 - 84*v
def argZ (v : J) := arm101 v (argY v)
def splitD (v : J) := 1-4*v*(-1-argY v)

def atRow (v : K) (a b : K) : J × J :=
  let y := argY ⟨v,0⟩
  let z := argZ ⟨v,0⟩
  rows101 ⟨v,0⟩ ⟨y.val,a⟩ ⟨z.val,b⟩

def detLower (v : K) :=
  let p := atRow v 1 0
  let q := atRow v 0 1
  p.1.d*q.2.d-p.2.d*q.1.d

abbrev Valid (v : K) := (den101 ⟨v,0⟩ (argY ⟨v,0⟩)).val ≠ 0 ∧
    (splitD ⟨v,0⟩).val ≠ 0 ∧ (atRow v 0 0).1.val = 0 ∧ (atRow v 0 0).2.val = 0

theorem legal : Valid 0 ∧ Valid 27 ∧ Valid 66 ∧ Valid 25 := by decide +kernel

theorem lower_three : detLower 27 = 90 ∧ detLower 66 = 90 ∧ detLower 25 = 26 := by
  decide +kernel

#print axioms legal
#print axioms lower_three
end StructureCompetition.Physical45.CompensationRoots.Check101
