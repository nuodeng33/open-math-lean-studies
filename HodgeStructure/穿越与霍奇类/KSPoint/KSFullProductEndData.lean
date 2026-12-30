import KSFullLineMatrixArrow

namespace KSProductEnd
open CategoryTheory KSVisibleProduct KSGlobalBlock KSLineMatrix
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
open KSGrid (Node)
open KSTag (actual Selection proper)
open KSReceipt (Tables)
open KSRectangular (Total Ambient)
open KSFragment (Pieces cell)
open KSStrip (East West eastPairs westPairs)
open DerivedCategory CategoryTheory.Limits
open scoped KSPartition KSOctet KSTag
variable (D : Tables)

abbrev baseObj (p : Node) : Ambient := Q.obj (base p)

def H (j : Vertex) : East (fun i => baseObj (i,j)) := fun e => KSActualProduct.east D e j
def V (i : Vertex) : West (fun j => baseObj (i,j)) := fun e => KSActualProduct.west D i e

abbrev entries : Slot baseObj := table (H D) (V D)

theorem fromComponents {a b c d : Node}
    {f : ShiftedHom (baseObj a) (baseObj b) (1:ℤ)}
    {g : ShiftedHom (baseObj b) (baseObj d) (1:ℤ)}
    {r : ShiftedHom (baseObj a) (baseObj c) (1:ℤ)}
    {s : ShiftedHom (baseObj c) (baseObj d) (1:ℤ)}
    (e : KSJointCuts.cancels a b c d f g r s) : KSStrip.chain f g r s := by
  apply KSGlobalBlock.vanish (components a) (components d)
  intro u v
  rw [KSFragment.cellAdd,
    ←KSFragment.matrix (components a) (components b) (components d),
    ←KSFragment.matrix (components a) (components c) (components d)]
  exact e u v

end
end KSProductEnd