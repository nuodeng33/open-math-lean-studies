import SevenSiteProjection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section

/-- Coefficients of t,t²,t³,t⁴ in the cubic layer of the marked product,
at the fixed pure shape, as in NIL-SECANT-44 / nil_secant44.py position(third=True).
Input x is a−Y = the mark line; z is the other lower arm coordinate. -/
def upperPositive (α lam e v x z : ℝ) : Fin 4 → ℝ :=
  let Y := -1 - x
  let h : ℝ := -1/3
  let j : ℝ := -671/516
  let m : ℝ := -783751277/183184128
  let g := 1+7*lam/3
  let tg := 1-lam/3
  let D := 1-4*v*x
  let B := Y+v
  let J := (1+4*x*Y-z*D)/2
  let ph3 := ((1)+v*((-1)-(1)))-J
  let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
  let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-J-h*ph3
  let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
  let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*j^2-j-x
  ![B*e+J*g+ph3*tg+α*(c0*m+d0*j+d1)+2*lam*(c0*j+c1),
    e+2*x*g+B*tg+α*(2*j*m*v+m+d0*h)+2*lam*(j^2*v+j+x+c0*h),
    2*e*v+tg+g+2*α*h*m*v+2*lam*h*(2*j*v+1),
    v*(2*tg+2*lam*h^2)]

/-- One identity controls every mark and lower arm, before picking upper parameters. -/
theorem upper_affine (α lam e v x z : ℝ) (i : Fin 4) :
  upperPositive α lam e v x z i =
  upperPositive α lam e 0 0 0 i + v*(upperPositive α lam e 1 0 0 i-upperPositive α lam e 0 0 0 i) +
  x*(upperPositive α lam e 0 1 0 i-upperPositive α lam e 0 0 0 i) := by
  fin_cases i <;> dsimp [upperPositive] <;> ring

/-- In particular exact simultaneous interpolation holds for all finite marks
and for the zero mark, for all four positive cubic-layer coefficients. -/
theorem upper_common_line (α lam e A C v z : ℝ) (i : Fin 4) :
  upperPositive α lam e v (A+C*v) z i =
  upperPositive α lam e 0 A 0 i + v*(upperPositive α lam e 1 (A+C) 0 i - upperPositive α lam e 0 A 0 i) := by
  rw [upper_affine α lam e v (A+C*v) z i,upper_affine α lam e 0 A 0 i,upper_affine α lam e 1 (A+C) 0 i]
  ring

/-- Even for a curved lower branch the ordinary derivative at zero gives the
same slope, provided the x-velocity is C. No smoothness of the z-arm is assumed. -/
theorem upper_true_jet {X Z : ℝ → ℝ} {A C : ℝ} (hX : HasDerivAt X C 0)
  (α lam e : ℝ) (i : Fin 4) :
  HasDerivAt (fun v => upperPositive α lam e v (X v) (Z v) i)
   (upperPositive α lam e 1 (A+C) 0 i-upperPositive α lam e 0 A 0 i) 0 := by
  let a := upperPositive α lam e 0 0 0 i
  let b := upperPositive α lam e 1 0 0 i-a
  let c := upperPositive α lam e 0 1 0 i-a
  have deriv : HasDerivAt (fun v : ℝ => a+v*b+X v*c) (0+1*b+C*c) 0 :=
    ((hasDerivAt_const _ _).add ((hasDerivAt_id' _).mul_const b)).add (hX.mul_const c)
  have hf : (fun v => upperPositive α lam e v (X v) (Z v) i) = (fun v => a+v*b+X v*c) :=
    funext (fun v => upper_affine α lam e v (X v) (Z v) i)
  rw [hf]
  convert deriv using 1
  dsimp [a,b,c]
  rw [upper_affine α lam e 1 (A+C) 0 i,upper_affine α lam e 0 A 0 i]
  ring
#print axioms upper_affine
#print axioms upper_common_line
#print axioms upper_true_jet
end
end StructureCompetition.Physical45.CompensationRoots

