import KSFullProductEndWhole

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

theorem active :
    arrow D≠0 := by
  intro t
  have e := KSGlobalBlock.observe large large (entries D) (src 0,0) (dst 0,0)
  rw [←show arrow D=KSGlobalBlock.build large large (entries D) from rfl,t,
    KSFragment.cellZero] at e
  rw [entries,eastEntry] at e
  exact KSActualProduct.liveEast D 0 0 e.symm

theorem detects (p q : Node) (u : actual p) (v : actual q) :
    read D ⟨p,u⟩ ⟨q,v⟩≠0 ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  rw [formula]
  have shape : cell (components p) (components q) (entries D p q) u v≠0 → KSGrid.Arrow p q := by
    intro t
    apply KSLineMatrix.edge (H D) (V D)
    intro z
    apply t
    rw [entries,z,KSFragment.cellZero]
  constructor
  · intro w
    have a := shape w
    refine ⟨a,?_⟩
    cases a with
    | left e j =>
      rw [entries,eastEntry] at w
      exact (KSJointCuts.eastIff D e j u v).mp w
    | right e i =>
      rw [entries,westEntry] at w
      exact (KSJointCuts.westIff D i e u v).mp w
  rintro ⟨a,h⟩
  cases a with
  | left e j =>
    rw [entries,eastEntry]
    exact (KSJointCuts.eastIff D e j u v).mpr h
  | right e i =>
    rw [entries,westEntry]
    exact (KSJointCuts.westIff D i e u v).mpr h

theorem grade (x y : Index) (e : read D x y≠0) :
    KSGrid.height y.1=KSGrid.height x.1+1 :=
  KSGrid.raises ((detects D x.1 y.1 x.2 y.2).mp e).1

def closed (W : Selection) :=
  ∀ p q u v, read D ⟨p,u⟩ ⟨q,v⟩≠0 → W p u=true → W q v=true

theorem strict (W : Selection) (w : proper W) (e : closed D W) : KSTag.sum W<0 :=
  KSJointCuts.negative D W w (fun p q u v t =>
    e p q u v ((detects D p q u v).mpr ((KSJointCuts.exactGraph D p q u v).mp t)))

end
end KSProductEnd