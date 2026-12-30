import KSFullCocycleRowsDiamonds

namespace KSCocycleRows
open CategoryTheory KSSite KSCarrier
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSUntie (twistFor)
variable {L : KSSeed.LatticeMap} (d : KSSingle.Twelve L)

abbrev positive (L : KSSeed.LatticeMap) := rows (twistFor false) (directRegular L)
abbrev negative (L : KSSeed.LatticeMap) := rows (twistFor true) (oppositeRegular L)

def x : Input (positive L) :=
  chain (twistFor false) (directRegular L) (KSCovering.forward d) (directEdges d)

def y : Input (negative L) :=
  chain (twistFor true) (oppositeRegular L) (KSCovering.backward d) (oppositeEdges d)

theorem first : pairedUp (x d) :=
  squares _ (directRegular L) (KSCovering.forward d) (directEdges d) (KSNetwork.paths d)

theorem second : pairedUp (y d) :=
  squares _ (oppositeRegular L) (KSCovering.backward d) (oppositeEdges d) (KSNetwork.dualPaths d)

end
end KSCocycleRows