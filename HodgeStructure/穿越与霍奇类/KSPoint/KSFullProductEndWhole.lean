import KSFullProductEndBackward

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

theorem rules : Rules (H D) (V D) :=
  ⟨atForward D,atBackward D,fun a b => fromComponents (KSJointCuts.mixed D a b)⟩

abbrev Whole := Q.obj (⨁ base)

def large : Pieces Whole Node := KSGlobalBlock.direct Q base

abbrev Index := Σ p, actual p

def fineParts : Pieces Whole Index :=
  KSGlobalBlock.refinePieces large components

def arrow : ShiftedHom Whole Whole (1:ℤ) :=
  KSGlobalBlock.build large large (entries D)

def read (x y : Index) := cell fineParts fineParts (arrow D) x y

theorem nil :
    (arrow D).comp (arrow D) (show (1:ℤ)+1=2 by decide)=0 :=
  KSGlobalBlock.twice large (entries D) (KSLineMatrix.zero _ _ (rules D))

theorem formula (p q : Node) (u : actual p) (v : actual q) :
    read D ⟨p,u⟩ ⟨q,v⟩ = cell (components p) (components q) (entries D p q) u v :=
  KSGlobalBlock.identify large large components components (entries D) _ _ _ _

end
end KSProductEnd