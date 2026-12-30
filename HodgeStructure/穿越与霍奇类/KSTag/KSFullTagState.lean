import KSFullTagCover

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Position (b : Bool) (s : Vertex) := Desc b (KSGrid.shape s)

def reference (b : Bool) (s : Vertex) (r : Position b s) : Atlas.Base Four :=
  sectionAt b (kind s) (KSGrid.shape s) (stamp b (KSGrid.shape s) r)

theorem exactView (b : Bool) (s : Vertex) (r : Position b s) :
    view b s (reference b s r) = stamp b (KSGrid.shape s) r := by
  rw [view,reference,retract,stampFixed]

def region (b : Bool) (s : Vertex) (r : Position b s) :=
  {p : Atlas.Base Four | view b s p = stamp b (KSGrid.shape s) r}

theorem regionInj (b : Bool) (s : Vertex) : Function.Injective (region b s) := by
  intro a r h
  have y : reference b s a ∈ region b s r := h ▸
    (show reference b s a ∈ region b s a from exactView b s a)
  exact stampInj b _ ((exactView b s a).symm.trans y)

theorem atOrigin (b : Bool) (s : Vertex) (r : Position b s) :
    Atlas.levelAt (vertex b s) (Atlas.chart (reference b s r) (reference b s r)) := by
  rw [atLevel,Atlas.returns (Atlas.central _)]
  exact ⟨r,exactView _ _ _⟩

theorem sameRegion (b : Bool) (s : Vertex) (r : Position b s) (x : Ambient Four)
    (h : Atlas.project x ∈ region b s r) :
    Atlas.leaf (vertex b s) x = region b s r := by
  ext p
  rw [onLeaf b s p x,show view b s (Atlas.project x) = _ from h]
  rfl

theorem isRegion (b : Bool) (s : Vertex) (r : Position b s) :
    region b s r =
      connectedComponentIn (Atlas.levelSet (vertex b s)) (reference b s r) := by
  let p := reference b s r
  let x := Atlas.chart p p
  have a : Atlas.project x = p := Atlas.returns (Atlas.central _)
  have c := Atlas.component _ x (atOrigin b s r)
  rw [sameRegion b s r x (by rw [a];exact exactView _ _ _),a] at c
  exact c

theorem setUnion (b : Bool) (s : Vertex) :
    Atlas.levelSet (vertex b s) = ⋃ r, region b s r := by
  ext p
  rw [Set.mem_iUnion]
  change Atlas.levelAt _ (Atlas.chart p p) ↔ _
  rw [atLevel,Atlas.returns (Atlas.central _)]
  rfl

end
end KSTag