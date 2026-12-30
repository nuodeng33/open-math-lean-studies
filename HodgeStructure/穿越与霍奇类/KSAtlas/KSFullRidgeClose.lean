import KSFullRidgeOpen

namespace KSRidge
open KSLane KSBlock KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Lift grid reset)
open KSSingle (move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSplice (firstMap lastMap cross)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

variable [FiniteDimensional ℂ Y] (L : Diagram X Y Z)

variable (p : Bool) {U : KSDeck.System (Y →ₗ[ℂ] ℂ)} (T : Lift U)
  (a d : (grid (Y →ₗ[ℂ] ℂ)).Total)

def post (z : V) (H : (grid (Y →ₗ[ℂ] ℂ)).Total) :=
  into (fun m => (lastMap (reset m z) Y).realizes 4 (data z T H m))

def ends :=
  verified (U:=U) a d (fun _ => defaultD Y) (last s t) (here s t)
    (L.close p false) (L.close p true) (fun z l => (post T (move s t z) l).comp (switch s t))

omit [Module ℂ X] [Module ℂ Z] in
theorem final (h : KSAssembly.finish T a d t)
    (u : ∀ z, L.close p false z = (exiting (move s t z) T a).comp (switch s t))
    (v : ∀ z, L.close p true z = (exiting (move s t z) T d).comp (switch s t)) :
    ends s t L p T a d := by
  have m : verified (U:=U) a d (fun _ => defaultD Y) (fun z => product (doubleD z))
      (onSupport t) (fun z => exiting z T a) (fun z => exiting z T d) (post T) := h
  have e := carry m (move s t) (fun _ => defaultD Y) (last s t)
    (switch s t) (switch t s) (AddMonoidHom.id _) (AddMonoidHom.id _)
    (fun _ => full s t Y) (fun _ => KSPorts.same _)
  exact relabel e _ _ u v

end
end KSRidge