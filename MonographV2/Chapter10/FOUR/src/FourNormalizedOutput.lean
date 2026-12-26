import FourNormalizedChange
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section

def freePoly (Y : Poly) (u : Free4) : Poly :=
  C (u 0)+C (u 1)*Y+C (u 2)*Y^2+C (u 3)*Y^4

def normalizedOutput (a : ℝ) (q : Shape9) (u p : Free4) : Poly :=
  let Y : Poly := X+C a
  let N := (Y^4+C (q 0/2+q 2)*Y^2+C (q 1/2+q 3)*Y)*
    (Y^4+C (q 0/2-q 2)*Y^2+C (q 1/2-q 3)*Y)
  let U := freePoly Y u
  let D := C (q 4)*Y^4+C (q 5+q 4*q 0/2)*Y^2+C (q 6+q 4*q 1/2)*Y+C (q 7)
  (N+U)^2-D^2+C (q 8)*N+freePoly Y p

theorem normalizedOutput_eq (a : ℝ) (q : Shape9) (u p : Free4) :
    let α := -2*q 2*q 3
    let v := -2*q 4*q 5
    let w := -2*q 4*q 6
    let z := α*(q 4)^2-2*q 5*q 6
    let h := Hchange q u
    let r := Rchange q u p
    let hh : Fin 7 → ℝ := ![h 0,h 1,h 2,0,h 3,q 1,q 0]
    let rr : Fin 5 → ℝ := ![r 0,r 1,r 2,0,r 3]
    normalizedOutput a q u p = (highPoly a hh α)^2+lowPoly a hh rr v w z := by
  dsimp
  apply Polynomial.funext
  intro x
  simp [normalizedOutput,freePoly,highPoly,lowPoly,Hchange,Rchange]
  ring

#print axioms normalizedOutput_eq
end
end MF01.FourBoundary
