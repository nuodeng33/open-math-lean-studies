import KSFullAssemblySource

namespace KSAssembly
open KSBlock KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (reset)
open KSSeed (Period)
open KSSingle (coords mark)
open KSLane (signed total start out into endAt matrix)
variable {X Y Z A : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

open KSPlane (grid Lift)
open KSInflate (read)
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

variable {U : KSDeck.System (X →ₗ[ℂ] ℂ)} (T : Lift U) (P : (grid (X →ₗ[ℂ] ℂ)).Total)
    (x : Γ → KSUnary.Word → Box (X →ₗ[ℂ] Y)) (y : Γ → KSUnary.Word → Box (Y →ₗ[ℂ] ℂ))

def last :=
    signed (defaultD X) (KSLane.product (oneD z b Y)) (into (receives z b x)) ∧
    signed (KSLane.product (oneD z b Y)) (KSLane.product (doubleD z))
      (endAt (label b) (inserts z b y)) ∧
    (endAt (label b) (inserts z b y)).comp (into (receives z b x)) = exiting z T P

omit [FiniteDimensional ℂ Y] in
theorem terminal (a : ∀ m, KSJoin.late (reset m z) b (x m) (y m) (data z T P m))
    (h : depends b x) : last z b T P x y :=
  diagonalIn z b x y (data z T P) a h

end
end KSAssembly