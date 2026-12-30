import KSFullPlaneComparison

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable

inductive DeckEdge : ∀ (p q : KSGrid.Node), actual p → actual q → Prop
  | horizontal (e : Edge) (j : Vertex) (r : KSGrid.Labels) (x y : KSPatch.D)
      (t : KSAmbient.left e j r x y) (s : joined false (KSAmbient.band e) x) :
      DeckEdge (src e,j) (dst e,j)
        (index (src e,j) (KSGrid.tag (src e,j) r))
        (index (dst e,j) (KSGrid.tag (dst e,j) r))
  | vertical (e : Edge) (j : Vertex) (r : KSGrid.Labels) (x y : KSPatch.D)
      (t : KSAmbient.right e j r x y) (s : joined true (KSAmbient.band e) x) :
      DeckEdge (j,dst e) (j,src e)
        (index (j,dst e) (KSGrid.tag (j,dst e) r))
        (index (j,src e) (KSGrid.tag (j,src e) r))

theorem synchronize (p q : KSGrid.Node) (u : actual p) (v : actual q) :
    DeckEdge p q u v ↔ KSAmbient.Passage p q u v := by
  constructor
  · intro h
    cases h with
    | horizontal e j r x y t => exact .horizontal e j r x y t
    | vertical e j r x y t => exact .vertical e j r x y t
  intro h
  cases h with
  | horizontal e j r x y t =>
    exact .horizontal e j r x y t (anywhere _ _ _ (KSAmbient.acts _ _ _ t.1).1)
  | vertical e j r x y t =>
    exact .vertical e j r x y t (anywhere _ _ _ (KSAmbient.acts _ _ _ t.1).1)

theorem incidence (p q : KSGrid.Node) (u : actual p) (v : actual q) :
    DeckEdge p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty :=
  (synchronize _ _ _ _).trans (KSAmbient.along _ _ _ _)

def constrained (W : Selection) :=
  ∀ p q u v, KSLive.present p u → KSLive.present q v → DeckEdge p q u v →
    W p u = true → W q v = true

theorem cut (W : Selection) (m : proper W) (h : constrained W) : KSTag.sum W < 0 :=
  KSAmbient.negative W m fun p q u v a c t => h p q u v a c ((synchronize _ _ _ _).mpr t)

end
end KSPlane