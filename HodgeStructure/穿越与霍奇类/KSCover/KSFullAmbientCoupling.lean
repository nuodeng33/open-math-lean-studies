import KSFullAmbientScenes

namespace KSAmbient
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable

inductive Passage : ∀ (p q : KSGrid.Node), actual p → actual q → Prop
  | horizontal (e : Edge) (j : Vertex) (r : KSGrid.Labels) (x y : KSPatch.D)
      (t : left e j r x y) :
      Passage (src e,j) (dst e,j)
        (index (src e,j) (KSGrid.tag (src e,j) r))
        (index (dst e,j) (KSGrid.tag (dst e,j) r))
  | vertical (e : Edge) (j : Vertex) (r : KSGrid.Labels) (x y : KSPatch.D)
      (t : right e j r x y) :
      Passage (j,dst e) (j,src e)
        (index (j,dst e) (KSGrid.tag (j,dst e) r))
        (index (j,src e) (KSGrid.tag (j,src e) r))

theorem actualEdge {p q : KSGrid.Node} {u : actual p} {v : actual q}
    (h : Passage p q u v) :
    KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  cases h with
  | horizontal e j r => exact ⟨.left e j,meeting (.left e j) r⟩
  | vertical e j r => exact ⟨.right e j,meeting (.right e j) r⟩

theorem atEvery {p q : KSGrid.Node} (a : KSGrid.Arrow p q) (r : KSGrid.Labels) :
    Passage p q (index p (KSGrid.tag p r)) (index q (KSGrid.tag q r)) := by
  cases a with
  | left e j => exact .horizontal e j r _ _ (front e j r)
  | right e j => exact .vertical e j r _ _ (back e j r)

theorem along (p q : KSGrid.Node) (u : actual p) (v : actual q) :
    Passage p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  refine ⟨actualEdge,?_⟩
  rintro ⟨a,t⟩
  obtain ⟨s,rfl⟩ := indexOnto p u
  obtain ⟨r,rfl⟩ := indexOnto q v
  obtain ⟨w,rfl,rfl⟩ := (incident a s r).mp t
  exact atEvery a w

def assignment (W : KSTag.Selection) :=
  ∀ p q u v, KSLive.present p u → KSLive.present q v → Passage p q u v →
    W p u = true → W q v = true

theorem negative (W : KSTag.Selection) (p : proper W) (f : assignment W) :
    KSTag.sum W < 0 :=
  KSLive.cut W p fun i j u v h => f i j u v h.1 h.2.1
    ((along _ _ _ _).mpr ((KSLive.incidence _ _ _ _).mp h))

theorem all :
    Nat.card (Σ p, actual p) = 71651844 ∧
    (∀ p u, KSLive.present p u) ∧
    (∀ p q u v, Passage p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    (∀ W, proper W → assignment W → KSTag.sum W < 0) :=
  ⟨KSTag.number,KSLive.assigned,along,negative⟩

end
end KSAmbient