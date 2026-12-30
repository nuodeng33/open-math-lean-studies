import KSFullTagSplit

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas

theorem asLeaf {I B : Type*} [Fintype B] [DecidableEq B] (S : Shape I B)
    (x : Ambient B) (p : Base B) :
    p ∈ leaf S x ↔ ∃ v, S.onSupport x v ∧ project v = p := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,S.inSupport x z,rfl⟩
  rintro ⟨v,h,rfl⟩
  exact Atlas.onLeaf _ _ _ h

theorem componentPair (s t : Vertex) (x : Ambient Eight) (p : Base Eight) :
    p ∈ leaf (pair s t) x ↔
      lhs p ∈ leaf (vertex false s) (lhs x) ∧ rhs p ∈ leaf (vertex true t) (rhs x) := by
  rw [asLeaf,asLeaf,asLeaf]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨a,b⟩ := (paired s t x v).mp h
    exact ⟨⟨lhs v,a,rfl⟩,⟨rhs v,b,rfl⟩⟩
  rintro ⟨⟨l,a,r⟩,⟨q,b,u⟩⟩
  exact ⟨Sum.elim l q,(paired _ _ _ _).mpr ⟨a,b⟩,ext r u⟩

def sheet (p : KSGrid.Node) (r : KSGrid.Component p) :=
  {y : Base Eight | lhs y ∈ region false p.1 r.1 ∧ rhs y ∈ region true p.2 r.2}

def root (p : KSGrid.Node) (r : KSGrid.Component p) : Base Eight :=
  Sum.elim (reference false p.1 r.1) (reference true p.2 r.2)

theorem contains (p : KSGrid.Node) (r : KSGrid.Component p) : root p r ∈ sheet p r :=
  ⟨exactView false p.1 r.1,exactView true p.2 r.2⟩

theorem unique (p : KSGrid.Node) (r e : KSGrid.Component p) (x : Base Eight)
    (h : x ∈ sheet p r) (g : x ∈ sheet p e) : r=e :=
  Prod.ext (stampInj false _ ((Eq.symm h.1).trans g.1))
    (stampInj true _ ((Eq.symm h.2).trans g.2))

theorem exclusive (p : KSGrid.Node) : Function.Injective (sheet p) := by
  intro r e h
  exact unique p r e _ (contains p r) (by rw [←h];exact contains p r)

theorem allLevels (p : KSGrid.Node) (x : Ambient Eight) :
    levelAt (pair p.1 p.2) x ↔ ∃ r, project x ∈ sheet p r := by
  rw [levels,atLevel,atLevel]
  constructor
  · rintro ⟨⟨a,u⟩,⟨b,v⟩⟩
    exact ⟨(a,b),u,v⟩
  rintro ⟨r,h⟩
  exact ⟨⟨r.1,h.1⟩,⟨r.2,h.2⟩⟩

theorem atBase (p : KSGrid.Node) (r : KSGrid.Component p) (x : Ambient Eight)
    (h : project x ∈ sheet p r) :
    KSHeight.carrier (pair p.1 p.2) x = sheet p r := by
  have t := (allLevels p x).mpr ⟨r,h⟩
  rw [KSHeight.carrier,←Atlas.component _ _ t]
  ext y
  rw [componentPair,sameRegion false p.1 r.1 (lhs x) h.1,
      sameRegion true p.2 r.2 (rhs x) h.2]
  rfl

end
end KSTag