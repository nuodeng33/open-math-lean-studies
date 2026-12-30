import KSFullLiftsEnds

namespace KSLifts
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSAssembly (initial entry turnedA turnedB turnedC)
open KSSeed (Period)
open KSBlock (stage singleBar)
open KSRidge (Diagram R B P)
open KSSpine (positive negative)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

def entire {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] (u : Diagram X Y Z) :=
  (∀ i, localMap (u.a i)) ∧ (∀ p i, localMap (u.b p i)) ∧
  (∀ p j, Morph (simple (P Y)) (each Period (singleBar Z)) (u.c p j)) ∧
  (∀ j, Morph (each Period (singleBar Z)) (each Γ stage) (u.d j))

theorem direct : entire (positive X) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have g := startGate (!i) (u:=fun m z => initial X z i m)
      (fun m => displayed 4 4 (!i) (!i) _ (X.fromR i) rfl m)
    rw [Bool.not_not] at g
    exact g
  · intro p i
    exact outGate i (u:=fun m z => entry X z 4 i p i m)
      (fun m => displayed 4 4 i i _ (X.enter p i) rfl m)
  · intro p j
    exact incoming 4 5 j (u:=fun m z => KSAssembly.exit X z 5 j p j m)
      (fun m => displayed 5 5 j j _ (X.leave p j) rfl m)
  intro j
  exact endGate 4 5 j (u:=fun m z => KSAssembly.final X z j m)
    (fun m => displayed 5 5 (!j) (!j) _ (X.toR j) rfl m)

end
end KSLifts