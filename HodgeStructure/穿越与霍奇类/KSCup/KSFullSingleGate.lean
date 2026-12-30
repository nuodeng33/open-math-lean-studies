import KSFullSingleChange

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
open KSPlane (admissible)
open KSDeck (reversal)
open KSArrow (slotAt)
variable (L : LatticeMap) (k : Fin 6) (p i : Bool)

def entering : Lift (KSArrow.before L k p i) :=
  (KSPlane.incoming L (admissible k) i).hom (KSPlane.ambient L (admissible k) p)

def leaving : Lift (KSArrow.after L k p i) :=
  (KSPlane.ambient L (admissible k) p).hom (KSPlane.outgoing L (admissible k) i)

def closing : Lift (KSArrow.terminal L i) :=
  (KSPlane.outgoing L (admissible 5) i).hom Lift.constant

theorem enterAt (b : Bool) (t : slotAt k b = KSCov.first i)
    (a : Δ) (z : V) (e : mark b a = 0) (h : KSReframe.normal b z) :
    (entering L k p i).U a z (KSArrow.enter L k p i z) =
    KSArrow.enter L k p i (KSPlane.shift a z) := by
  let v := measured (admissible k) a z
  have s := cut k b a z e h
  rw [t] at s
  apply LinearMap.ext
  intro X
  change (KSPlane.ambient L (admissible k) p).U a z
      (KSArrow.enter L k p i z (((KSPlane.incoming L (admissible k) i).U a z).symm X)) = _
  rw [ambient,incoming]
  have m : KSArrow.enter L k p i z = (reversal L).enter v p i := by
    cases p <;> cases i <;> rfl
  rw [m,KSCov.enters _ _ _ _ _ s,LinearEquiv.apply_symm_apply,replacement,KSReframe.enters]
  rw [upper]
  cases p <;> cases i <;> rfl

theorem leaveAt (b : Bool) (t : slotAt k b = KSCov.lastAt i)
    (a : Δ) (z : V) (e : mark b a = 0) (h : KSReframe.normal b z) :
    (leaving L k p i).U a z (KSArrow.leave L k p i z) =
    KSArrow.leave L k p i (KSPlane.shift a z) := by
  let v := measured (admissible k) a z
  have s := cut k b a z e h
  rw [t] at s
  apply LinearMap.ext
  intro X
  change (KSPlane.outgoing L (admissible k) i).U a z
      (KSArrow.leave L k p i z (((KSPlane.ambient L (admissible k) p).U a z).symm X)) = _
  rw [outgoing,ambient]
  have m : KSArrow.leave L k p i z = (reversal L).leave v p i := by
    cases p <;> cases i <;> rfl
  rw [m,KSCov.leaves _ _ _ _ _ s,LinearEquiv.apply_symm_apply,replacement,KSReframe.leaves]
  rw [upper]
  cases p <;> cases i <;> rfl

theorem fromAt (a : Δ) (z : V) (e : mark (!i) a = 0) (h : KSReframe.normal (!i) z) :
    (KSPlane.incoming L (admissible 4) i).U a z (KSArrow.start L i z) =
    KSArrow.start L i (KSPlane.shift a z) := by
  have r := KSArrow.startVertex (reversal L) (KSDeck.step L)
    (measured (admissible 4) a z) i (cut 4 _ a z e h)
  rw [replacement,KSReframe.starts,upper] at r
  rw [incoming]
  cases i <;> exact r

theorem toAt (a : Δ) (z : V) (e : mark (!i) a = 0) (h : KSReframe.normal (!i) z) :
    (closing L i).U a z (KSArrow.finish z) = KSArrow.finish (KSPlane.shift a z) := by
  apply LinearMap.ext
  intro X
  let A := (KSPlane.outgoing L (admissible 5) i).U a z
  have r : KSKoszul.evaluation (A (A.symm X)) = KSKoszul.evaluation (A.symm X) := by
    unfold A
    rw [outgoing]
    exact KSArrow.finalVertex _ _ _ (cut 5 _ a z e h) _
  rw [LinearEquiv.apply_symm_apply] at r
  exact r.symm

end
end KSSingle