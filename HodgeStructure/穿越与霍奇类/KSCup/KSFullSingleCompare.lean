import KSFullSingleEndpoint

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift)
open KSDeck (Γ Sec V Slot Data input slots)
open KSSeed
open KSLocal (Reflection)
open KSUnary (Arrow Action)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
open KSDeck (Key)
open KSPlane (admissible)
open KSReframe (send)

theorem both (x y : KSLocal.Chart Key) (p : send low x=send low y)
    (q : send high x=send high y) : x=y := by
  cases x
  cases y
  exact congr (congr (congr (congrArg KSLocal.Chart.mk
    (testKey _ _ (congrArg KSLocal.Chart.x p) (congrArg KSLocal.Chart.x q)))
    (testKey _ _ (congrArg KSLocal.Chart.w p) (congrArg KSLocal.Chart.w q)))
    (testKey _ _ (congrArg KSLocal.Chart.a p) (congrArg KSLocal.Chart.a q)))
    (testKey _ _ (congrArg KSLocal.Chart.b p) (congrArg KSLocal.Chart.b q))

theorem measuredMove (s t : Fin 6) (a : Δ) (z : V) :
    measured (admissible t) (index s t a) (move s t z) =
    measured (admissible s) (0,a.2) z := by
  apply both
  · rw [lower,lower,rowMove]
  rw [upper,upper,←moveShift,rowMove,KSPlane.tangential]

def matchesFrame {W : KSDeck.System A} (T : Lift W) (s t : Fin 6)
    (U : KSDeck.System A) :=
  ∀ a z, T.U (index s t a) (move s t z) = U.U a.2 z

theorem matchesSelf {W : KSDeck.System A} (T : Lift W) (s : Fin 6) :
    matchesFrame T s s W := by
  intro a z
  have x : move s s z = z := by rw [move,exchange,KSPatch.splitGlue,KSPatch.unpackPackage]
  have y : index s s a = (0,a.2) := by
    change KSPlane.pack (exchange s s (KSPlane.labels (0,a.2))) = _
    rw [exchange,KSPatch.splitGlue,KSPlane.unpack]
  rw [x,y,T.tangent]

variable (L : LatticeMap) (s t : Fin 6)

theorem incomingMove (i : Bool) :
    matchesFrame (KSPlane.incoming L (admissible t) i) s t (KSDeck.incoming L (slots s) i) := by
  intro a z
  rw [incoming,measuredMove,←incoming,KSPlane.Lift.tangent]

theorem outgoingMove (i : Bool) :
    matchesFrame (KSPlane.outgoing L (admissible t) i) s t (KSDeck.outgoing L (slots s) i) := by
  intro a z
  rw [outgoing,measuredMove,←outgoing,KSPlane.Lift.tangent]

theorem ambientMove (p : Bool) :
    matchesFrame (KSPlane.ambient L (admissible t) p) s t (KSDeck.ambient L (slots s) p) := by
  intro a z
  rw [ambient,measuredMove,←ambient,KSPlane.Lift.tangent]

theorem enteringMove (p i : Bool) :
    matchesFrame (entering L t p i) s t (KSArrow.before L s p i) := by
  intro a z
  change LinearEquiv.arrowCongr _ _ = LinearEquiv.arrowCongr _ _
  rw [incomingMove L s t i a z,ambientMove L s t p a z]

theorem leavingMove (p i : Bool) :
    matchesFrame (leaving L t p i) s t (KSArrow.after L s p i) := by
  intro a z
  change LinearEquiv.arrowCongr _ _ = LinearEquiv.arrowCongr _ _
  rw [outgoingMove L s t i a z,ambientMove L s t p a z]

end
end KSSingle