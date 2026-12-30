import KSFullAssemblyForward

namespace KSAssembly
open KSBlock KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ slots)
open KSPlane (reset Lift admissible ambient incoming outgoing)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (a b c d dual convert)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L) (z : V)

open KSTurn (transpose)

def turnedA (i : Bool) (m : Γ) :=
  convert (KSTurn.evaluation (KSDeck.incoming L (slots 4) i)) (initial X z i m)
def turnedB (s : Fin 6) (t p i : Bool) (m : Γ) :=
  convert (transpose (KSDeck.incoming L (slots s) i) (KSDeck.ambient L (slots s) p))
    (entry X z s t p i m)
def turnedC (s : Fin 6) (t p i : Bool) (m : Γ) :=
  convert (transpose (KSDeck.ambient L (slots s) p) (KSDeck.outgoing L (slots s) i))
    (exit X z s t p i m)

theorem fixedB (s : Fin 6) (t p i : Bool) : depends t (turnedB X z s t p i) :=
  by
    intro m n h
    rw [turnedB,turnedB,fixedIn X z s t p i m n h]

theorem fixedC (s : Fin 6) (t p i : Bool) : depends t (turnedC X z s t p i) :=
  by
    intro m n h
    rw [turnedC,turnedC,fixedOut X z s t p i m n h]

def reverse :=
  (∀ p i, last z i (dual (dual (ambient L (admissible 4) p))) (oppositeA X p i)
    (turnedB X z 4 (!(!i)) p i) (turnedA X z i)) ∧
  (∀ i j p, let k := Reflection.which i j
    middle z true ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i)))
      (oppositeB X i j p) (turnedC X z k true p j) (turnedB X z k false p i)) ∧
  (∀ p i, first z (!i) (dual (ambient L (admissible 5) p)) (oppositeC X p i)
    (final X z i) (turnedC X z 5 i p i))

theorem opposite : reverse X z := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    apply terminal
    · exact fun m => (KSJoin.reverseAll X m (reset m z)).1 p i
    rw [Bool.not_not]
    exact fixedB _ _ _ _ _ _
  · intro i j p k
    apply via
    · exact fun m => (KSJoin.reverseAll X m (reset m z)).2.1 i j p
    · exact fixedC _ _ _ _ _ _
    exact fixedB _ _ _ _ _ _
  intro p i
  apply primary
  · exact fun m => (KSJoin.reverseAll X m (reset m z)).2.2 p i
  rw [Bool.not_not]
  exact fixedC _ _ _ _ _ _

end
end KSAssembly