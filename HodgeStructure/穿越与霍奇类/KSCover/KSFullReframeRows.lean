import KSFullReframeField

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSOuter Classical
open KSDeck (Key Slot V Γ PairFibre FourFibre)

def lift (x : Surface) : Pair := if x=0 then 0 else localZ x x

theorem liftValue (x : Surface) : quotient (lift x) = x := by
  rw [lift]
  split
  · next h => rw [map_zero,h]
  exact canon _

def rep (k : Fin 6) (p : KSPatch.D) : V :=
  KSPatch.unpack (lift ∘ KSPatch.split k p)

theorem covers (k : Fin 6) (p : KSPatch.D) : KSDeck.planeMap k (rep k p) = p := by
  apply KSDeck.inject k
  rw [KSDeck.descends,rep,KSPatch.packageUnpack]
  funext i
  exact liftValue _

def simple (k : Fin 6) (i : Bool) (p : KSPatch.D) :=
  KSPatch.split k p (if i then 1 else 0) = 0

theorem singles (k : Fin 6) (i : Bool) :
    KSDeck.planeMap k '' {z | normal i z} = {p | simple k i p} := by
  ext p
  constructor
  · rintro ⟨z,h,rfl⟩
    rw [Set.mem_ofPred_eq,simple,KSDeck.descends]
    cases i
    · change quotient (z 2,z 3) = 0
      change z 2 = 0 ∧ z 3 = 0 at h
      rw [h.1,h.2]
      exact map_zero _
    change quotient (z 0,z 1) = 0
    change z 0 = 0 ∧ z 1 = 0 at h
    rw [h.1,h.2]
    exact map_zero _
  intro h
  refine ⟨rep k p,?_,covers _ _⟩
  have z : lift 0 = 0 := by simp [lift]
  have a : lift (KSPatch.split k p (if i then 1 else 0)) = 0 := by
    rw [show KSPatch.split k p (if i then 1 else 0) = 0 from h,z]
  cases i <;> exact ⟨congrArg Prod.fst a,congrArg Prod.snd a⟩

theorem allFour (p : KSPatch.D) :
    (simple 4 false p ↔ (KSPatch.tuple p).h 0 = 0) ∧
    (simple 4 true p ↔ (KSPatch.tuple p).h 3 = 0) ∧
    (simple 5 false p ↔ (KSPatch.tuple p).h 1 = 0) ∧
    (simple 5 true p ↔ (KSPatch.tuple p).h 2 = 0) :=
  ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

variable (L : LatticeMap)

theorem coevaluationFamily (p i : Bool) :
    KSDeck.reg (fun z => (seed L).enter (slot 4 z) p i) := by
  apply KSDeck.operator
  intro x
  have e := KSDeck.entering L (KSDeck.slots 4) p i (KSDeck.const x)
  cases p <;> cases i <;> exact e

theorem evaluationFamily (p i : Bool) :
    KSDeck.reg (fun z => (seed L).leave (slot 5 z) p i) := by
  apply KSDeck.operator
  intro x
  have e := KSDeck.leaving L (KSDeck.slots 5) p i (KSDeck.const x)
  cases p <;> cases i <;> exact e

end
end KSReframe