import KSFullPatchUniversal

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSHol

def source (b : Bool) (u : KSCov.Choices) := KSCov.inFrame b u

def intertwiners (b : Bool) (v : Keys) (u : KSCov.Choices) (z : V) :=
  KSCov.adapted (KSSeed.before b) (u (-v)).val (u v).val (v.val z)

theorem underChange (b : Bool) (u : KSCov.Choices) (v : Keys) :
    ∃ A : KSCov.Coeff,
      A.read = (source b u).θ v ∧
      ∀ᶠ z in 𝓝 (0:V), op (A.fn z) = intertwiners b v u z :=
  ⟨KSCov.constrained (KSSeed.before b) u v,rfl,KSCov.actualGerm _ _ _⟩

def parity (b : Bool) (p : D) (i j : Bool) :=
  let k := KSLocal.Reflection.which i j
  let w := physical b k p
  KSCov.realized (KSGerm.domain.mixed (Fin 2)) (fun u => KSCov.middle (KSCov.gauges b u) w i j)
    (fun u => (source b u).via w false i j)
    (fun u => (source b u).via w true i j)

def start (b : Bool) (p : D) (j : Bool) :=
  let w := physical b 4 p
  KSCov.realized (KSGerm.domain.source (Fin 2)) (fun u => KSCov.full (KSCov.gauges b u) w j)
    (fun u => (source b u).source w j false)
    (fun u => (source b u).source w j true)

def endAt (b : Bool) (p : D) (j : Bool) :=
  let w := physical b 5 p
  KSCov.realized (KSGerm.domain.target (Fin 2)) (fun u => KSCov.target (KSCov.gauges b u) w j)
    (fun u => (source b u).target w j false)
    (fun u => (source b u).target w j true)

def holds (b : Bool) (p : D) : Fin 6 → Prop :=
  ![parity b p false false,parity b p false true,parity b p true false,parity b p true true,
     (∀ j, start b p j),(∀ j, endAt b p j)]

theorem pairHolds (b : Bool) (p : D) (i j : Bool)
    (h : (tuple (onBase b p)).meets (KSLocal.Reflection.which i j)) : parity b p i j := by
  unfold parity
  dsimp only
  rw [given _ _ _ h]
  let k := KSLocal.Reflection.which i j
  exact (KSCov.outputs b (readA b k p) (readB b k p)).1 i j

theorem startHolds (b : Bool) (p : D) (h : (tuple (onBase b p)).meets 4) (j : Bool) :
    start b p j := by
  unfold start
  dsimp only
  rw [given _ _ _ h]
  exact (KSCov.outputs b (readA b 4 p) (readB b 4 p)).2.1 j

theorem endHolds (b : Bool) (p : D) (h : (tuple (onBase b p)).meets 5) (j : Bool) :
    endAt b p j := by
  unfold endAt
  dsimp only
  rw [given _ _ _ h]
  exact (KSCov.outputs b (readA b 5 p) (readB b 5 p)).2.2 j

theorem valid (b : Bool) (p : D) (k : Fin 6) (h : (tuple (onBase b p)).meets k) : holds b p k := by
  fin_cases k
  · exact pairHolds b p false false h
  · exact pairHolds b p false true h
  · exact pairHolds b p true false h
  · exact pairHolds b p true true h
  · exact startHolds b p h
  exact endHolds b p h

end
end KSPatch