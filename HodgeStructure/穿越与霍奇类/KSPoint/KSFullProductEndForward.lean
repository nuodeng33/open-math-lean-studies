import KSFullProductEndData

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

theorem atForward (j : Vertex) : eastPairs (H D j) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := KSJointCuts.forwardValid D j
  exact ⟨fromComponents e0,
    fromComponents e1,
    fromComponents e2,
    fromComponents e3,
    fromComponents e4,
    fromComponents e5,
    fromComponents e6,
    fromComponents e7⟩

end
end KSProductEnd