import KSFullRidgePlane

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

variable (p : Bool) {U : KSDeck.System Y} (T : Lift U) (a d : (grid Y).Total)

def pre (z : V) (H : (grid Y).Total) :=
  out (fun m => (firstMap (reset m z) Y).realizes 4 (data z T H m))

def begins :=
  verified (U:=U) a d r (fun _ => defaultD Y) (onSupport s)
    (L.start p false) (L.start p true) (pre T)

omit [Module ℂ X] [Module ℂ Z] in
theorem first (h : KSAssembly.launch T a d s)
    (u : ∀ z, L.start p false z = entering z T a)
    (v : ∀ z, L.start p true z = entering z T d) :
    begins s L p T a d :=
  relabel (U:=U) (P:=a) (Q:=d) (D:=r) (E:=fun _ => defaultD Y)
    (K:=onSupport s) (F:=fun z => entering z T a) (G:=fun z => entering z T d)
    (H:=pre T) h _ _ u v

end
end KSRidge