import KSFullSingleMatrix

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
open KSPlane (marked character Admissible admissible)
open KSReframe (send)

variable {v : KSLocal.Chart Slot} (h : Admissible v) (a : Δ) (z : V)

theorem currentC : read h.c a z = (measured h a z).c := by
  apply testKey
  · rfl
  simp only [moved,KSLocal.Chart.c,map_sub,map_add,measured]
  rfl

theorem currentD : read h.d a z = (measured h a z).d := by
  apply testKey
  · rfl
  simp only [moved,KSLocal.Chart.d,map_sub,map_sub,measured]
  rfl

theorem currentY : read h.y a z = (measured h a z).y := by
  apply testKey
  · rfl
  simp only [moved,KSLocal.Chart.y,map_sub,map_sub,measured]
  rfl

theorem currentZ : read h.z a z = (measured h a z).z := by
  apply testKey
  · rfl
  simp only [moved,KSLocal.Chart.z,map_add,map_sub,measured]
  rfl

variable (L : LatticeMap)

theorem incoming (i : Bool) :
    (KSPlane.incoming L h i).U a z = KSCov.entry (KSDeck.step L) (measured h a z) i := by
  cases i <;> rfl

theorem outgoing (i : Bool) :
    (KSPlane.outgoing L h i).U a z = KSCov.exit (KSDeck.step L) (measured h a z) i := by
  cases i <;> rfl

theorem ambient (p : Bool) :
    (KSPlane.ambient L h p).U a z = KSCov.full (KSDeck.step L) (measured h a z) p := by
  cases p
  · rfl
  change KSCov.Change.four (KSDeck.step L (read h.c a z)) (KSDeck.step L (read h.d a z))
    (KSDeck.step L (read h.y a z)) (KSDeck.step L (read h.z a z)) = _
  rw [currentC,currentD,currentY,currentZ]
  rfl

theorem replacement : KSCov.replace (KSDeck.reversal L) (KSDeck.step L) =
    KSReframe.restriction high (KSReframe.seed L) := by
  have t : (KSCov.replace (KSDeck.reversal L) (KSDeck.step L)).θ =
      (KSReframe.restriction high (KSReframe.seed L)).θ := by
    funext x
    have c : (KSDeck.step L x).A * (KSDeck.reversal L).θ x =
        L.inversion (-(high x)) * (KSDeck.step L (-x)).A := by
      have e := L.reversePull (-x.2) (-x.1)
      have k : displacement (-x.2) = -displacement x.2 := map_neg KSDeck.holonomy _
      rw [neg_neg,neg_neg,k,←neg_add] at e
      exact e.symm
    rw [←KSCov.reverse,KSCov.Change.value,c,mul_assoc,KSCov.Change.right,mul_one]
    rfl
  exact (Reflection.mk.injEq _ _ _ _).mpr t

end
end KSSingle