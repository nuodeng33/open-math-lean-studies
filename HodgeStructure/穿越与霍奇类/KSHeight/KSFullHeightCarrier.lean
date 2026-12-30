import KSFullHeightMarks

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas

variable {I J B : Type*} [Fintype B] [DecidableEq B]

def carrier (S : Shape I B) (t : Ambient B) :=
  connectedComponentIn (levelSet S) (project t)

theorem inCarrier {S : Shape I B} {t : Ambient B} (h : levelAt S t) :
    project t ∈ carrier S t := by rw [carrier,←component _ _ h];exact originIn _ _

theorem linesIn {S : Shape I B} {t : Ambient B} (h : levelAt S t) (c : B → ℤ)
    (p : fixed S c) (z : Pair) :
    project (Data.tracePoint t c z) ∈ carrier S t := by
  rw [carrier,←component _ _ h]
  exact lineIn S c p t z

theorem directionIn {S : Shape I B} {T : Shape J B} {t v : Ambient B}
    (h : levelAt S t) (e : carrier S t ⊆ carrier T v) (c : B → ℤ)
    (p : fixed S c) : fixed T c := by
  have g : carrier T v ⊆ levelSet T := connectedComponentIn_subset _ _
  apply nextTo T t ((onLevel T t).mp (g (e (inCarrier h))))
  exact fun z => g (e (linesIn h c p z))

theorem sameDirections {S : Shape I B} {T : Shape J B} {t v : Ambient B}
    (h : levelAt S t) (g : levelAt T v) (e : carrier S t = carrier T v) (c : B → ℤ) :
    fixed S c ↔ fixed T c :=
  ⟨directionIn h e.subset c,directionIn g e.symm.subset c⟩

theorem sameComponent {S : Shape I B} {t v : Ambient B}
    (h : levelAt S t) :
    carrier S t = carrier S v ↔ project t ∈ carrier S v := by
  constructor
  · intro p
    rw [←p]
    exact inCarrier h
  intro p
  exact (connectedComponentIn_eq p).symm

end
end KSHeight