import KSFullFactorsEnds

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (opening closing)
open KSPush (a b c d dual convert)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

def panels :=
  (∀ p i, both (!(!i)) (incoming L (admissible 4) i) (ambient L (admissible 4) p)
    (fun m z => b X m z 4 (!(!i)) p i)) ∧
  (∀ p i, both i (ambient L (admissible 5) p) (outgoing L (admissible 5) i)
    (fun m z => c X m z 5 i p i)) ∧
  (∀ i j p, let k := Reflection.which i j
    both false (incoming L (admissible k) i) (ambient L (admissible k) p)
      (fun m z => b X m z k false p i) ∧
    both true (ambient L (admissible k) p) (outgoing L (admissible k) j)
      (fun m z => c X m z k true p j))

theorem legs : panels X := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    exact paired (!(!i)) (incoming L (admissible 4) i) (ambient L (admissible 4) p)
      (opening X p i).2 _ (fun m z => KSPush.openingB X m z p i)
  · intro p i
    exact paired i (ambient L (admissible 5) p) (outgoing L (admissible 5) i)
      (closing X p i).1 _ (fun m z => KSPush.closingC X m z p i)
  intro i j p k
  exact ⟨paired false (incoming L (admissible k) i) (ambient L (admissible k) p)
      (KSPaths.middle X i j p).1 _ (fun m z => KSPush.middleB X m z i j p),
    paired true (ambient L (admissible k) p) (outgoing L (admissible k) j)
      (KSPaths.middle X i j p).2 _ (fun m z => KSPush.middleC X m z i j p)⟩

end
end KSFactors