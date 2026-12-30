import KSFullAssemblyTarget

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

variable [FiniteDimensional ℂ Z]
    {U : KSDeck.System (X →ₗ[ℂ] Z)} (T : Lift U) (P : (grid (X →ₗ[ℂ] Z)).Total)
    (x : Γ → KSUnary.Word → Box (X →ₗ[ℂ] Y)) (y : Γ → KSUnary.Word → Box (Y →ₗ[ℂ] Z))

def middle :=
    signed (total (oneD z b X)) (defaultD Y) (out (emits z b x)) ∧
    signed (defaultD Y) (KSLane.product (oneD z (!b) Z)) (into (receives z (!b) y)) ∧
    (into (receives z (!b) y)).comp (out (emits z b x)) = crossing z b T P

omit [FiniteDimensional ℂ Y] in
theorem via (a : ∀ m, KSJoin.middle (reset m z) b (x m) (y m) (data z T P m))
    (h : depends b x) (r : depends (!b) y) : middle z b T P x y :=
  crossed z b x y (data z T P) a h r

end
end KSAssembly