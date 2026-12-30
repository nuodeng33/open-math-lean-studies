import KSFullLiftsWhole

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

theorem reverse : entire (negative X) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have g := startGate (!i) (u:=fun m z => KSAssembly.final X z i m)
      (fun m => displayed 5 5 (!i) (!i) _ (X.toR i) rfl m)
    rw [Bool.not_not] at g
    exact g
  · intro p i
    exact outGate i (u:=fun m z => turnedC X z 5 i p i m)
      (fun m => after Module.Dual.transpose (displayed 5 5 i i _ (X.leave p i) rfl m))
  · intro p j
    exact incoming 5 4 j (u:=fun m z => turnedB X z 4 j p j m)
      (fun m => after Module.Dual.transpose (displayed 4 4 j j _ (X.enter p j) rfl m))
  intro j
  exact endGate 5 4 j (u:=fun m z => turnedA X z j m)
    (fun m => after (Module.Dual.eval ℂ KSDeck.PairFibre)
      (displayed 4 4 (!j) (!j) _ (X.fromR j) rfl m))

end
end KSLifts