import PositiveUpper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Filter Topology
private def copyRows (v Y z : ℝ) : ℝ × ℝ :=
 let h : ℝ := -1/3
 let j : ℝ := -671/516
 let m : ℝ := -783751277/183184128
 let M := -1/3-2*m
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let J := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*Y^2-2*z*Y*D+v*(1-z^2*D))/4
 let arm := Y+v*z
 let ph3 := ((1)+v*((-1)-(1)))-J
 let ph2 := ((0)+v*((0)-(0)))-K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-J-h*ph3
 let c2 := ((2981/516)+v*((869/258)-(2981/516)))-j*ph3-ph2
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*j^2-j-x
 let d2 := ((6596951591/183184128)+v*((387211765/91592064)-(6596951591/183184128)))-j*c0-c1-m*ph3
 let f := c2-(1-z)*c0/2-arm*c1
 let q := d2-(1-z)*d0/2-arm*d1
 (f+2*j/M*q,q)


private def L (Y z : ℝ) : ℝ := -22*Y^2*z/3 - 409509694*Y*z/68474599 + 233850595*Y/68474599 - 11*z^2/12 - 214408183*z/205423797 + 6945520109/821695188
private def Q (Y z : ℝ) : ℝ := -11*Y*z^2/3 - 11*z^2/3 + 233850595*z/68474599
def phiPrime (Y : ℝ) : ℝ := 205423797*Y^2+86419726*Y+58644168
theorem phiPrime_pos (Y : ℝ) : 0 < phiPrime Y := by
 unfold phiPrime
 nlinarith [sq_nonneg (Y+1/4),sq_nonneg Y]
private theorem first_splitting (v Y z : ℝ) :
 (reciprocalRows v Y z).1 = (-11/205423797)*Phi Y + v*(L Y z+v*Q Y z) := by
 change (copyRows v Y z).1 = _
 dsimp [copyRows,L,Q,Phi]
 ring
private theorem contact_coefficient {y : ℝ} (hp : Phi y=0) :
 L y (zeroArm y) = (-11/205423797)*phiPrime y*tangentSlope y := by
 have e : L y (zeroArm y) - ((-11/205423797)*phiPrime y)*tangentSlope y =
     Phi y*((-14794096728426186643771704390825495101168270623229/114913065907618063483812583156220057915025766296139227318)+(-1130380201276219651000125936144612665533663020633/12768118434179784831534731461802228657225085144015469702)*y) := by
   dsimp [L,zeroArm,phiPrime,tangentSlope,Phi];ring
 rw [hp,zero_mul,sub_eq_zero] at e
 exact e
private theorem derivPhi (y : ℝ) : HasDerivAt Phi (phiPrime y) y := by
  let h := hasDerivAt_id' y
  have d := (((((h.pow 3).const_mul 68474599).add ((h.pow 2).const_mul 43209863)).add (h.const_mul 58644168)).add_const 154132926)
  convert d using 1
  · rfl
  · dsimp [phiPrime];ring
/-- Along any differentiable germ of the actual simultaneous lower system at
zero, the contact velocity is forced; it is not an interpolation premise. -/
theorem true_contact_velocity {Y Z : ℝ → ℝ} {s : ℝ}
 (dY : HasDerivAt Y s 0) (dZ : DifferentiableAt ℝ Z 0)
 (germ : ∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v) = (0,0)) :
 s = -(tangentSlope (Y 0)) := by
  obtain ⟨hp,hz⟩ := (reciprocal_contact _ _).mp (germ.self_of_nhds)
  let U := fun v => L (Y v) (Z v) + v * Q (Y v) (Z v)
  have hY := dY.differentiableAt
  have hU : DifferentiableAt ℝ U 0 := by dsimp [U,L,Q];fun_prop
  have he : HasDerivAt (fun v => (-11/205423797)*Phi (Y v)+v*U v)
    ((-11/205423797)*(phiPrime (Y 0)*s)+(1*U 0+0*deriv U 0)) 0 :=
    (((derivPhi (Y 0)).comp 0 dY).const_mul _).add ((hasDerivAt_id' 0).mul hU.hasDerivAt)
  have g : (fun v => (-11/205423797)*Phi (Y v)+v*U v) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [germ] with v hv
    change (-11/205423797)*Phi (Y v)+v*(L (Y v) (Z v)+v*Q (Y v) (Z v))=0
    rw [← first_splitting,hv]
  have de := he.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq g)
  simp [U,hz,contact_coefficient hp] at de
  have hv : phiPrime (Y 0)*(s+tangentSlope (Y 0)) = 0 := by linarith [de]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hv).resolve_left (ne_of_gt (phiPrime_pos _)))
#print axioms true_contact_velocity
end
end StructureCompetition.Physical45.CompensationRoots

