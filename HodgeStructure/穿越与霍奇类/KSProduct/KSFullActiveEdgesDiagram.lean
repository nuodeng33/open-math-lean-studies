import KSFullStrongProductUnderlying

namespace KSActiveEdges
open CategoryTheory KSCocycleRows
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V surface planeMap)
open KSCarrier (Objects Arrows)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSIncidence (activeIndex)
open KSTurning (atBase)
open KSUntie (twistFor)
open KSCrossGrid (signedInput horizontal vertical)
open KSProbe (seen)
open NineTable (Edge)
open KSConvey (Ambient)
open scoped KSSite KSProbe

def objects (U : Objects Row) : Objects Ambient where
  root := DerivedCategory.Q.obj U.root
  west i := DerivedCategory.Q.obj (U.west i)
  center i := DerivedCategory.Q.obj (U.center i)
  east i := DerivedCategory.Q.obj (U.east i)
  finish := DerivedCategory.Q.obj U.finish

def diagram {U : Objects Row} (u : Input U) : Arrows (objects U) where
  α i := KSJet.represented (u.α i)
  β i j := KSJet.represented (u.β i j)
  γ i j := KSJet.represented (u.γ i j)
  δ i := KSJet.represented (u.δ i)

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (d : KSSingle.Twelve L)

theorem direct :
    KSMoved.singleAt (twistFor false) 4 5 (diagram (x d)) := by
  let a := directRegular L
  let b := KSCovering.forward d
  let c := directEdges d
  have z := KSMoved.footprint (twistFor false) a b c _ (KSVisible.forward d)
  exact KSMoved.singles _ _ _ _ _ z (KSLeading.forward d)

theorem dual :
    KSMoved.singleAt (twistFor true) 5 4 (diagram (y d)) := by
  let a := oppositeRegular L
  let b := KSCovering.backward d
  let c := oppositeEdges d
  have z := KSMoved.footprint (twistFor true) a b c _ (KSVisible.backward d)
  exact KSMoved.singles _ _ _ _ _ z (KSLeading.backward d)

end
end KSActiveEdges