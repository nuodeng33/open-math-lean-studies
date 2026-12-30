import KSFullContactHit

namespace KSVisibleProduct
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet Base Eight)
open KSTag (actual lhs rhs region)
open KSGrid (Node)
open KSOctet (space)
open KSRectangular (Total Ambient)
open KSPartition (Sections)
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSTag
variable (p q : Node)

def join (x : space) : Base Eight := Sum.elim x.1 x.2
def sides (z : Base Eight) : space := (lhs z,rhs z)

theorem joined (z : Base Eight) : join (sides z)=z := KSTag.ext rfl rfl
theorem split (x : space) : sides (join x)=x := rfl

def subset (u : actual p) := join ⁻¹' u.val

theorem covered (u : actual p) : IsClosed (subset p u) := by
  obtain ⟨r,rfl⟩ := KSTag.indexOnto p u
  have a : IsClosed (region false p.1 r.1) :=
    isOpen_compl_iff.mp (KSWall.complement (KSComponent.left _) _).isOpen
  have b : IsClosed (region true p.2 r.2) :=
    isOpen_compl_iff.mp (KSWall.complement (KSComponent.right _) _).isOpen
  exact (a.preimage continuous_fst).inter (b.preimage continuous_snd)

theorem unique (u v : actual p) (x : space) (h : x ∈ subset p u) (k : x ∈ subset p v) :
    u=v := by
  obtain ⟨r,rfl⟩ := KSTag.indexOnto p u
  obtain ⟨s,rfl⟩ := KSTag.indexOnto p v
  exact congrArg (KSTag.index p) (KSTag.unique p r s (join x) h k)

def division : Sections (actual p) :=
  ⟨subset p,covered p,unique p⟩

theorem product (x : space) :
    (∃ u : actual p, x ∈ subset p u) ↔
      x.1 ∈ levelSet (vertex false p.1) ∧ x.2 ∈ levelSet (vertex true p.2) := by
  constructor
  · rintro ⟨u,h⟩
    exact KSIncidence.positions u (join x) h
  rw [KSTag.setUnion,KSTag.setUnion]
  rintro ⟨h,k⟩
  obtain ⟨i,s⟩ := Set.mem_iUnion.mp h
  obtain ⟨j,t⟩ := Set.mem_iUnion.mp k
  exact ⟨KSTag.index p (i,j),s,t⟩

theorem meet (u : actual p) (v : actual q) :
    (subset p u ∩ subset q v).Nonempty ↔ (u.val ∩ v.val).Nonempty := by
  constructor
  · rintro ⟨x,s,t⟩
    exact ⟨join x,s,t⟩
  rintro ⟨z,h⟩
  refine ⟨sides z,?_⟩
  change join (sides z) ∈ u.val ∩ v.val
  rwa [joined]

end
end KSVisibleProduct