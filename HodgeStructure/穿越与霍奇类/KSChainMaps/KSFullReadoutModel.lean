import KSFullReadoutComparison

namespace KSReadout
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift grid)
open KSSingle (coords)
open KSShift (plain one two)
open KSSplice (firstMap lastMap cross)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

def fromDouble {U : KSDeck.System X} (T : Lift U) (s t : (grid X).Total) :=
  paired (E:=fun z => two ℂ (coords false z) (coords true z)) (G:=fun _ => plain X)
    T (fun z => firstMap z X) s t

def toDouble {U : KSDeck.System (X →ₗ[ℂ] ℂ)} (T : Lift U) (s t : (grid (X →ₗ[ℂ] ℂ)).Total) :=
  paired (E:=fun _ => plain X) (G:=fun z => two ℂ (coords false z) (coords true z))
    T (fun z => lastMap z X) s t

def through {U : KSDeck.System (X →ₗ[ℂ] Y)} (T : Lift U) (b : Bool)
    (s t : (grid (X →ₗ[ℂ] Y)).Total) :=
  paired (E:=fun z => one X (coords b z)) (G:=fun z => one Y (coords (!b) z))
    T (fun z => cross z b) s t

end
end KSReadout