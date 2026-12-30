import KSFullPathsTrace

namespace KSPaths
open KSSheet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible)
open KSSingle (Twelve entering leaving)
open KSArrow (slotAt firstEdge lastEdge firstMixed lastMixed)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : Twelve L)

def startsAt (p i : Bool) (x : KSArrow.Opening L p i) :=
  let U := KSPlane.incoming L (admissible 4) i
  tracks U U 4 4 (!i) (!i) (X.fromR i) x.1 ∧
    tracks (entering L 4 p i) (entering L 4 p i) 4 4 (!(!i)) i (X.enter p i) x.2

def crossesAt (i j p : Bool) (x : KSArrow.Middle L i j p) :=
  let k := Reflection.which i j
  tracks (entering L 4 p i) (entering L k p i) k 4 false i (X.enter p i) x.1 ∧
    tracks (leaving L 5 p j) (leaving L k p j) k 5 true j (X.leave p j) x.2

def endsAt (p i : Bool) (x : KSArrow.Closing L p i) :=
  let U := KSSingle.closing L i
  tracks (leaving L 5 p i) (leaving L 5 p i) 5 5 i i (X.leave p i) x.1 ∧
    tracks U U 5 5 (!i) (!i) (X.toR i) x.2

theorem first (p i : Bool) : startsAt X p i (opening X p i) :=
  ⟨observedStart _ _,observedIn X 4 (!(!i)) p i (by rw [Bool.not_not,firstEdge])⟩

theorem via (i j p : Bool) : crossesAt X i j p (middle X i j p) :=
  ⟨observedIn X _ false p i (firstMixed i j),observedOut X _ true p j (lastMixed i j)⟩

theorem last (p i : Bool) : endsAt X p i (closing X p i) :=
  ⟨observedOut X 5 i p i (lastEdge i),observedEnd _ _⟩

def attached :=
  (∀ p i, startsAt X p i (opening X p i)) ∧
  (∀ i j p, crossesAt X i j p (middle X i j p)) ∧
  (∀ p i, endsAt X p i (closing X p i))

theorem located : attached X := ⟨first X,via X,last X⟩

theorem determined :
    (∀ p i, ∃! x, startsAt X p i x) ∧
    (∀ i j p, ∃! x, crossesAt X i j p x) ∧
    (∀ p i, ∃! x, endsAt X p i x) := by
  refine ⟨fun p i => ⟨_,first X p i,?_⟩,
    fun i j p => ⟨_,via X i j p,?_⟩,fun p i => ⟨_,last X p i,?_⟩⟩
  · intro x h
    exact Prod.ext (forces h.1 (first X p i).1) (forces h.2 (first X p i).2)
  · intro x h
    exact Prod.ext (forces h.1 (via X i j p).1) (forces h.2 (via X i j p).2)
  intro x h
  exact Prod.ext (forces h.1 (last X p i).1) (forces h.2 (last X p i).2)

end
end KSPaths