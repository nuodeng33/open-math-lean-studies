import KSFullReframePush

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov
open KSDeck (Key Slot V Γ)

def value (z : V) : Slot →+ Pair := (AddMonoidHom.fst _ _).comp (KSDeck.read 0 z)

def slot (k : Fin 6) (z : V) := send (value z) (KSDeck.slots k)

theorem rowVector (k : Fin 6) (z : V) :
    KSPatch.vector (slot k z) = KSPatch.glue k (KSPatch.arrange z) := by
  rw [slot,vector]
  exact KSDeck.inSlots z k

theorem onBase (k : Fin 6) (z : V) :
    send quotient (slot k z) = KSPatch.tuple (KSDeck.planeMap k z) := by
  apply (Function.LeftInverse.injective KSPatch.tupleVec)
  rw [vector,rowVector,KSPatch.vecTuple]
  rfl

theorem parameter (k : Fin 6) (z : V) :
    KSLocal.Chart.split k (slot k z) =
      ⟨(z 2,z 3),(z 0,z 1),(z 4,z 5),(z 6,z 7)⟩ := by
  have p := KSPatch.splitGlue k (KSPatch.arrange z)
  rw [←rowVector,KSPatch.split,KSPatch.tupleVec] at p
  have h := congrArg KSPatch.tuple p
  rw [KSPatch.tupleVec] at h
  exact h

theorem crossing (k : Fin 6) {z : V} (h : KSDeck.plane z) : (slot k z).meets k := by
  obtain ⟨a,b,c,d⟩ := h
  have p := parameter k z
  rw [a,b,c,d] at p
  exact ⟨congrArg KSLocal.Chart.x p,congrArg KSLocal.Chart.w p⟩

def normal (i : Bool) (z : V) :=
  if i then z 0 = 0 ∧ z 1 = 0 else z 2 = 0 ∧ z 3 = 0

theorem firstAt {i : Bool} {z : V} (h : normal i z) : (slot 4 z).h (KSCov.first i)=0 := by
  have p := parameter 4 z
  cases i
  · exact (congrArg KSLocal.Chart.x p).trans (Prod.ext h.1 h.2)
  exact (congrArg KSLocal.Chart.w p).trans (Prod.ext h.1 h.2)

theorem lastAt {i : Bool} {z : V} (h : normal i z) : (slot 5 z).h (KSCov.lastAt i)=0 := by
  have p := parameter 5 z
  cases i
  · exact (congrArg KSLocal.Chart.x p).trans (Prod.ext h.1 h.2)
  exact (congrArg KSLocal.Chart.w p).trans (Prod.ext h.1 h.2)

end
end KSReframe