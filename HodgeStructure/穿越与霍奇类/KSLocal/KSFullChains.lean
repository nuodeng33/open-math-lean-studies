import KSFullOuter

namespace KSKoszul
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

def middleMap (H : Both (M →ₗ[R] N)) := assemble (restore H)
def middleView (F : Box M →ₗ[R] Box N) := dualize (view F)

theorem middleViewMap (H : Both (M →ₗ[R] N)) : middleView (middleMap H) = H := by
  rw [middleView,middleMap,viewAssemble,roundOther]

theorem middleMapView (F : Box M →ₗ[R] Box N) : middleMap (middleView F) = F := by
  rw [middleMap,middleView,roundTrip,assembleView]

theorem middleD (f g : R × R) (H : Both (M →ₗ[R] N)) (x : Box M) :
    middleMap (product f g H) x = deriv f g (middleMap H) x := by
  rw [middleMap,restoreChain,actionsDifferential,middleMap]

theorem middleLast (t : M →ₗ[R] N) (x : Box M) :
    middleMap (bottom (bottom t)) x = top t x := by
  rw [middleMap,restoredSlot,actionsSlot]

end KSKoszul

namespace KSLocal.Reflection
open KSKoszul
variable {T I R : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [CommRing R]
    (L : Reflection T I R) (v : KSLocal.Chart T)

def startLeg (i : Bool) (x : Both R) :=
  act (L.start v i) (if i then forgetF x else forgetG x)

def endLeg (j : Bool) (x : Box (PairBox I R)) :=
  if j then addF (act evaluation x) else addG (act evaluation x)

theorem startClosed (f g : R × R) (i : Bool) (x : Both R) :
    D (if i then g else f) (L.startLeg v i x) + L.startLeg v i (product f g x) = 0 := by
  cases i
  · exact outgoingG _ f g x
  · exact outgoingF _ f g x

omit [DecidableEq I] in
theorem endClosed (f g : R × R) (j : Bool) (x : Box (PairBox I R)) :
    product f g (endLeg j x) + endLeg j (D (if j then g else f) x) = 0 := by
  cases j
  · exact incomingG _ f g x
  · exact incomingF _ f g x

theorem startComposition (p i : Bool) (x : Both R) :
    sourceMap (bottom (bottom (L.source v p i))) x =
       L.enter v p i (L.startLeg v i x 0) := by
  rw [sourceLast,source,startLeg,act,←map_smul,←map_smul,smul_eq_mul,mul_one]
  cases i <;> rfl

theorem mixedComposition (p i j : Bool) (x : Box (PairBox I R)) :
    middleMap (bottom (bottom (L.via v p i j))) x =
       bottom (L.leave v p j (L.enter v p i (x 0))) := by
  rw [middleLast]
  exact (composition _ _ x).symm

theorem endComposition (p j : Bool) (x : FourBox I R) :
    targetMap (bottom (bottom (L.target v p j))) x =
       endLeg j (bottom (L.leave v p j x)) := by
  rw [targetLast,endLeg,actBottom]
  cases j
  · exact (addBoth _).symm
  · rfl

theorem identities (f g : R × R) :
    (∀ (i : Bool) x, D (if i then g else f) (L.startLeg v i x) +
       L.startLeg v i (product f g x) = 0) ∧
    (∀ j (x : Box (PairBox I R)), product f g (endLeg j x) +
       endLeg j (D (if j then g else f) x) = 0) ∧
    (∀ p i j x, L.enter v p i (D f x 0) = 0 ∧
       D g (bottom (L.leave v p j (L.enter v p i (x 0)))) = 0 ∧
       middleMap (bottom (bottom (L.via v p i j))) x =
         bottom (L.leave v p j (L.enter v p i (x 0)))) ∧
    (∀ p i x, sourceMap (bottom (bottom (L.source v p i))) x =
        L.enter v p i (L.startLeg v i x 0)) ∧
    (∀ p j x, targetMap (bottom (bottom (L.target v p j))) x =
        endLeg j (bottom (L.leave v p j x))) := by
  refine ⟨L.startClosed v _ _,endClosed _ _,?_,L.startComposition v,L.endComposition v⟩
  intro p i j x
  have h := L.summandsDifferential v f g p i j x
  exact ⟨h.1,h.2.1,L.mixedComposition _ _ _ _ _⟩

end KSLocal.Reflection
