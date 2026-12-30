import KSFullVisibleBeginning

namespace KSVisible
open KSHit KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (grid Lift reset)
open KSSingle (move coords)
open KSBlock (doubleD defaultD oneD label entering exiting data)
open KSRidge (Diagram left right r last)
open KSSplice (firstMap lastMap cross)
open KSReadout (witnessed test sourceTest targetTest middleTest)
open KSShift (one plain two)
open KSPorts (onSupport)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t k : Fin 6) (b i j : Bool) (z : V)

variable [FiniteDimensional ℂ Y] {U : KSDeck.System (Y →ₗ[ℂ] ℂ)}
    (T : Lift U) {P : (grid (Y →ₗ[ℂ] ℂ)).Total}

theorem finish (h : witnessed (E:=fun _ => plain Y)
      (G:=fun z => two ℂ (coords false z) (coords true z)) T (fun z => lastMap z Y) P)
    (a : onSupport k z) :
    sees (mid Y) (defaultD Y) (KSLane.product (doubleD z)) (exiting z T P) := by
  obtain ⟨m,w,_⟩ := (KSPlane.one k z).mp a
  have q := targetTest (A:=Y) (reset m z) w
  exact outgoing (G:=doubleD z) (u:=KSBlock.late z (data z T P)) m
    (nonzero _ _ _ (whole Y) q.1 q.2.1 (h.1 m (reset m z)) (h.2 m (reset m z) w))

theorem post (h : witnessed (E:=fun _ => plain Y)
      (G:=fun z => two ℂ (coords false z) (coords true z)) T (fun z => lastMap z Y) P)
    (a : KSRidge.here s t z) :
    sees (mid Y) (defaultD Y) (last s t z)
      ((exiting (move s t z) T P).comp (KSRecode.switch s t)) :=
  changeChart (KSPorts.full s t Y) (KSPorts.same _) (KSWeighted.recodes t s _)
    (finish t (move s t z) T h a)

end
end KSVisible