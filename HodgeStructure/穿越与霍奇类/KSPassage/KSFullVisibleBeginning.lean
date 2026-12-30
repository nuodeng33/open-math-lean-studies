import KSFullHitTransport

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

variable [FiniteDimensional ℂ Y] {U : KSDeck.System Y}
    (T : Lift U) {P : (grid Y).Total}

theorem start (h : witnessed (E:=fun z => two ℂ (coords false z) (coords true z))
      (G:=fun _ => plain Y) T (fun z => firstMap z Y) P)
    (a : onSupport k z) :
    sees beginAt (r z) (defaultD Y) (entering z T P) := by
  obtain ⟨m,w,_⟩ := (KSPlane.one k z).mp a
  have q := sourceTest (A:=Y) (reset m z) w
  exact incoming (G:=doubleD z) (u:=KSBlock.early z (data z T P)) m
    (nonzero _ _ _ spanTwo q.1 q.2.1 (h.1 m (reset m z)) (h.2 m (reset m z) w))

end
end KSVisible