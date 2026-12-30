import KSFullJointCutsReverse

namespace KSJointCuts
open CategoryTheory KSVisibleProduct
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSReceipt (Tables)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet Base Eight)
open KSSeed (before)
open KSIncidence (activeIndex positions)
open KSTag (lhs rhs actual Selection proper)
open KSGrid (Node)
open NineTable (Edge src dst)
open KSFixedSide (readLeft readRight)
open DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSTag
variable (D : Tables)

open CategoryTheory.Limits
open KSOctet (space)
open KSAperture (atLift mapped)

scoped instance point (z : space) : HasDerivedCategory.{1} (ModuleCat.{0} (KSFlex.Local z)) :=
  HasDerivedCategory.standard _

abbrev stalk (z : space) := (atLift z).mapDerivedCategory

theorem vanishes (p : Node) (u : actual p) (z : space) :
    IsZero ((stalk z).obj (part p u)) ↔ z ∉ subset p u := by
  constructor
  · intro t d
    have e : IsZero (Q.obj ((mapped z).obj (summand p u))) :=
      t.of_iso ((atLift z).mapDerivedCategoryFactors.app (summand p u)).symm
    apply (precise p u z).mpr d
    apply (KSGeometricLocus.test _).mp
    exact e.eq_of_src _ _
  intro t
  apply KSProbe.off (atLift z)
  exact KSContact.absent (present p) u t

theorem occupies (p : Node) (u : actual p) : (subset p u).Nonempty := by
  obtain ⟨r,rfl⟩ := KSTag.indexOnto p u
  refine ⟨sides (KSTag.root p r),?_⟩
  change join (sides (KSTag.root p r)) ∈ KSTag.sheet p r
  rw [joined]
  exact KSTag.contains p r

theorem alive (p : Node) (u : actual p) : ¬ IsZero (part p u) := by
  intro h
  obtain ⟨z,m⟩ := occupies p u
  exact (vanishes p u z).mp ((stalk z).map_isZero h) m

theorem sameSupport (p q : Node) (u : actual p) (v : actual q)
    (e : part p u ≅ part q v) : subset p u=subset q v := by
  ext z
  have t := (stalk z).mapIso e
  constructor
  · intro a
    by_contra b
    exact (vanishes p u z).mp (((vanishes q v z).mpr b).of_iso t) a
  intro b
  by_contra a
  exact (vanishes q v z).mp (((vanishes p u z).mpr a).of_iso t.symm) b

theorem distinct (p : Node) (u v : actual p) (e : part p u ≅ part p v) : u=v := by
  obtain ⟨z,m⟩ := occupies p u
  exact KSVisibleProduct.unique p u v z m ((sameSupport p p u v e) ▸ m)

end
end KSJointCuts