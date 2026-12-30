import KSFullSheetNormalizer

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {U : KSDeck.System A} (T : Lift U)

open KSSingle (transfer move)
open KSPlane (admissible)
open KSDeck (slots)

variable {W : KSDeck.System A}
def matchAll (s t : Fin 6) (P : Lift W) :=
  ∀ a z, T.U (transfer s t a) (move s t z) = P.U a z

theorem matchSelf (s : Fin 6) : matchAll T s s T :=
  fun a z => by rw [transferSelf,KSSingle.self]

theorem toTangent (s t : Fin 6) (P : Lift W) (m : matchAll T s t P) :
    KSSingle.matchesFrame T s t W := by
  intro a z
  rw [KSSingle.indexValue,m,P.tangent]

theorem movement (s t : Fin 6) (a : Δ) (z : V) :
    KSSingle.measured (admissible t) (transfer s t a) (move s t z) =
      KSSingle.measured (admissible s) a z := by
  apply KSSingle.both
  · rw [KSSingle.lower,KSSingle.lower,KSSingle.rowMove]
  rw [KSSingle.upper,KSSingle.upper,←KSSingle.transferAction,KSSingle.rowMove]

variable (L : KSSeed.LatticeMap) (s t : Fin 6)

theorem fullIn (i : Bool) :
    matchAll (KSPlane.incoming L (admissible t) i) s t (KSPlane.incoming L (admissible s) i) := by
  intro a z
  rw [KSSingle.incoming,movement,←KSSingle.incoming]

theorem fullOut (i : Bool) :
    matchAll (KSPlane.outgoing L (admissible t) i) s t (KSPlane.outgoing L (admissible s) i) := by
  intro a z
  rw [KSSingle.outgoing,movement,←KSSingle.outgoing]

theorem fullAmbient (p : Bool) :
    matchAll (KSPlane.ambient L (admissible t) p) s t (KSPlane.ambient L (admissible s) p) := by
  intro a z
  rw [KSSingle.ambient,movement,←KSSingle.ambient]

theorem fullEntering (p i : Bool) :
    matchAll (KSSingle.entering L t p i) s t (KSSingle.entering L s p i) := by
  intro a z
  change LinearEquiv.arrowCongr _ _ = LinearEquiv.arrowCongr _ _
  rw [fullIn L s t i a z,fullAmbient L s t p a z]

theorem fullLeaving (p i : Bool) :
    matchAll (KSSingle.leaving L t p i) s t (KSSingle.leaving L s p i) := by
  intro a z
  change LinearEquiv.arrowCongr _ _ = LinearEquiv.arrowCongr _ _
  rw [fullOut L s t i a z,fullAmbient L s t p a z]

end
end KSSheet