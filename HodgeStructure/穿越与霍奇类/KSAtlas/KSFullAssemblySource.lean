import KSFullBlockPair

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

variable {U : KSDeck.System Y} (T : Lift U) (P : (grid Y).Total)
    (x : Γ → KSUnary.Word → Box X) (y : Γ → KSUnary.Word → Box (X →ₗ[ℂ] Y))

def first :=
    signed (total (doubleD z)) (total (oneD z (!b) X)) (start (label (!b)) (reduces z b x)) ∧
    signed (total (oneD z (!b) X)) (defaultD Y) (out (emits z (!b) y)) ∧
    (out (emits z (!b) y)).comp (start (label (!b)) (reduces z b x)) = entering z T P

omit [FiniteDimensional ℂ X] in
theorem primary (a : ∀ m, KSJoin.early (reset m z) b (x m) (y m) (data z T P m))
    (h : depends (!b) y) : first z b T P x y :=
  diagonal z b x y (data z T P) a h

end
end KSAssembly