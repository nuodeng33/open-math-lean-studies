import UpperContact
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology
def upperWhole (v Y : ℝ) := (1-4*v*(-1-Y))*(upperDen v Y)^2
def upperNumerator (α l e v Y : ℝ) :=
 let h : ℝ := -1/3
 let j : ℝ := -671/516
 let m : ℝ := -783751277/183184128
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let d := upperDen v Y
 let o := upperOff v Y
 let jn := ((1+4*x*Y)*d+o*D)/2
 let kn := ((2*Y+4*x*Y^2+v)*d^2+2*o*Y*D*d-v*o^2*D)/4
 let pn := (1-2*v)*d-jn
 let c0 := 155/258+v*(252/258)-h*B-j-2*x
 let c1n := ((-889/258)+v*(2731/516)-j*B)*d-jn-h*pn
 let d0 := (814281965/91592064)+v*((762497903-814281965)/91592064)-m-h*(2*j*v+1)
 let d1 := (-2195570761/91592064)+v*((51748235/20353792)+(2195570761/91592064))-B*m-h*c0-v*j^2-j-x
 D*(pn*e*d-kn*(1+7*l/3))+α*((c0*d1-2*x*c0*d0)*d^2+(d0-2*v*d1)*c1n*d)+l*(2*c0*c1n*d-2*x*c0^2*d^2-2*v*c1n^2)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem upper_cleared (α l e v Y : ℝ) (hd : upperDen v Y ≠ 0) (hD : 1-4*v*(-1-Y) ≠ 0) :
 upperWhole v Y*upperAlong α l e (v,Y) = upperNumerator α l e v Y := by
 dsimp only [upperWhole,upperAlong,upperConstant,upperArm,upperNumerator]
 field_simp [hd,hD]
 ring
#print axioms upper_cleared
theorem upper_whole_guard {y v : ℝ} (hy : y∈Ioo lo hi) (h : v=0 ∨ finiteTest y v⁻¹=0) :
 upperWhole v (y-tangentSlope y*v) ≠0 := by
 unfold upperWhole
 apply mul_ne_zero _ (pow_ne_zero _ (upperDen_guard hy h))
 have d := discriminant_all hy v
 convert (ne_of_gt d) using 1; ring
end
end StructureCompetition.Physical45.CompensationRoots
