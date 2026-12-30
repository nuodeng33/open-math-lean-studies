import KSFullRealizeBackward

namespace KSRealize
open CategoryTheory HomologicalComplex KSSite KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

theorem all :
    (∀ l : KSSeed.LatticeMap, forward l ∧ backward l) ∧
    (∀ l : KSSeed.LatticeMap, KSLocus.location (KSNetwork.directRegular l) ∧
      KSLocus.location (KSNetwork.oppositeRegular l)) ∧
    (∀ l : KSSeed.LatticeMap, KSVanishing.five (KSNetwork.directRegular l) ∧
      KSVanishing.five (KSNetwork.oppositeRegular l)) ∧
    (∃ D : KSReceipt.Tables, KSOutcome.actual D) ∧
    (∀ D : KSReceipt.Tables, KSOutcome.actual D) :=
  ⟨fun l => ⟨forwardAll l,backwardAll l⟩,KSLocus.all⟩

end
end KSRealize