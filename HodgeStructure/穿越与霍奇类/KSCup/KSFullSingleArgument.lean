import KSFullSingleCompare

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
variable [FiniteDimensional ℂ A]
open KSDeck (Key)
open KSReframe (seed slot)

theorem self (s : Fin 6) (z : V) : move s s z = z := by
  rw [move,exchange,KSPatch.splitGlue,KSPatch.unpackPackage]

variable (L : LatticeMap) (s t : Fin 6) (p i : Bool)

theorem enterValue (z : V) :
    KSArrow.enter L s p i z = (seed L).enter (slot s z) p i := by
  cases p <;> cases i <;> rfl

theorem leaveValue (z : V) :
    KSArrow.leave L s p i z = (seed L).leave (slot s z) p i := by
  cases p <;> cases i <;> rfl

theorem enterRestrict (z : V) : KSArrow.enter L t p i (move s t z) = KSArrow.enter L s p i z := by
  rw [enterValue,enterValue,rowMove]

theorem leaveRestrict (z : V) : KSArrow.leave L t p i (move s t z) = KSArrow.leave L s p i z := by
  rw [leaveValue,leaveValue,rowMove]

end
end KSSingle