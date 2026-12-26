import Ch4.Primitive
import Ch4.DropPlanes
import Prop47ActualDiskBoundary
import TauCeti.AlgebraicTopology.Singular.Sphere

/-! Chapter 4 §4.7. The two filling conditions on the actual compact spaces.
The canonical degree-24 mod-two class is computed on the original sphere
via its twenty-five free coefficients. No filling or parity is assumed. -/
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
noncomputable section
set_option maxRecDepth 1800

/-- The actual sphere map into the actual compactified orthonormal bundle,
not into the Grassmannian of all subspaces of the output cone. -/
def prop47SphereOmegaHat : C(DropSphere24,OmegaHatUnion) :=
  ⟨fun P=>⟨sphereFrame P.val,sphereFrame_mem_OmegaHatUnion P.property⟩,
    (prop47SphereFrame_continuous.comp continuous_subtypeVal).subtype_mk _⟩

abbrev H24Sphere := prop47HMod24.obj (TopCat.of DropSphere24)

theorem unique_fundamental : ∃! x : H24Sphere, x ≠ 0 := by
  let e := (DegreeDrop.sphereHomeo.symm.toHomotopyEquiv.singularHomologySphereIso
    (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) (n:=24) (by simp) (by decide)).toLinearEquiv
  let y : ULift.{0} (ZMod 2) := ⟨1⟩
  have h0 : y ≠ 0 := fun h => one_ne_zero (congrArg ULift.down h)
  refine ⟨e.symm y,?_,?_⟩
  · intro he
    apply h0
    rw [←e.apply_symm_apply y,he,map_zero]
  intro x hx
  have hn : (e x).down ≠ 0 := by
    intro hz
    apply hx
    apply e.injective
    rw [map_zero]
    exact ULift.ext hz
  have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  apply e.injective
  rw [e.apply_symm_apply]
  exact ULift.ext (h _ hn)

/-- The fundamental class has zero image in the frame bundle. -/
def FramedBounds : Prop :=
  (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom = 0

theorem framed_iff :
    FramedBounds ↔ ∃ x : H24Sphere, x ≠ 0 ∧
      (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x = 0 := by
  obtain ⟨u,hu,hunique⟩ := unique_fundamental
  unfold FramedBounds
  constructor
  · intro h
    exact ⟨u,hu,by rw [h,LinearMap.zero_apply]⟩
  rintro ⟨x,hx,he⟩
  apply LinearMap.ext
  intro y
  rw [LinearMap.zero_apply]
  by_cases hy : y = 0
  · rw [hy,map_zero]
  rw [(hunique y hy).trans (hunique x hx).symm]
  exact he

/-- An extension of the double cover over the literal disk. -/
def UnframedBounds : Prop :=
  ∃ F : Prop47Disk25 → Mat33, Continuous F ∧ (∀ d,F d ∈ OmegaUnion) ∧
    ∀ P : DropSphere24, F (prop47DiskBoundary P) = sphereProj P.val

def includeProjective (A : DegreeDrop.family) : OmegaUnion :=
  ⟨A.val,by
    obtain ⟨P,hP,e⟩ := A.property
    exact e ▸ sphereProj_mem_OmegaUnion hP⟩

theorem includeProjective_continuous : Continuous includeProjective :=
  continuous_subtypeVal.subtype_mk _

/-- Type-correct formulation as an extension of the actual covering map. -/
theorem unframed_iff_typed :
    UnframedBounds ↔ ∃ F : C(Prop47Disk25,OmegaUnion),
      (F ∘ prop47DiskBoundary) = includeProjective ∘ DegreeDrop.doubleCover := by
  constructor
  · rintro ⟨F,hc,hΩ,hB⟩
    exact ⟨⟨fun x => ⟨F x,hΩ x⟩,hc.subtype_mk _⟩,funext fun P => Subtype.ext (hB P)⟩
  rintro ⟨F,hF⟩
  exact ⟨fun x => (F x).val,continuous_subtypeVal.comp F.continuous,
    fun x => (F x).property,fun P => congrArg Subtype.val (congrFun hF P)⟩

def boundaryInclusion (u : DegreeDrop.Unit24) : Prop47Disk25 :=
  ⟨u.val,Metric.sphere_subset_closedBall u.property⟩

theorem boundary_identification (u : DegreeDrop.Unit24) :
    prop47DiskBoundary (DegreeDrop.sphereHomeo u) = boundaryInclusion u := by
  apply Subtype.ext
  have h := congrArg (fun z : DegreeDrop.Unit24 => z.val)
    (DegreeDrop.sphereHomeo.symm_apply_apply u)
  exact h

theorem unframed_iff_standard :
    UnframedBounds ↔ ∃ F : C(Prop47Disk25,OmegaUnion), ∀ u : DegreeDrop.Unit24,
      F (boundaryInclusion u) = includeProjective (DegreeDrop.doubleCover (DegreeDrop.sphereHomeo u)) := by
  rw [unframed_iff_typed]
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨F,fun u => by rw [←boundary_identification];exact congrFun hF _⟩
  rintro ⟨F,hF⟩
  refine ⟨F,funext ?_⟩
  intro P
  obtain ⟨u,rfl⟩ := DegreeDrop.sphereHomeo.surjective P
  simp only [Function.comp_apply,boundary_identification,hF]

theorem framed_no_fill_iff :
    ¬ FramedBounds ↔ Function.Injective
      (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom := by
  rw [framed_iff]
  constructor
  · intro h x y hxy
    by_contra hne
    apply h
    exact ⟨x-y,sub_ne_zero.mpr hne,by rw [map_sub,hxy,sub_self]⟩
  rintro h ⟨x,hne,hzero⟩
  apply hne
  apply h
  rw [hzero,map_zero]

def dropCoverOmega : C(DropSphere24,OmegaUnion) :=
  ⟨includeProjective ∘ DegreeDrop.doubleCover,
    includeProjective_continuous.comp DegreeDrop.doubleCover_continuous⟩

theorem unframed_nullhomotopic (h : UnframedBounds) : dropCoverOmega.Nullhomotopic := by
  obtain ⟨F,hF⟩ := unframed_iff_typed.mp h
  have e : F.comp prop47DiskBoundary = dropCoverOmega :=
    ContinuousMap.ext fun P => congrFun hF P
  rw [← e]
  exact ⟨_,⟨prop47DiskBoundaryHomotopy F⟩⟩

#print axioms prop47SphereOmegaHat
#print axioms H24Sphere
#print axioms unique_fundamental
#print axioms FramedBounds
#print axioms framed_iff
#print axioms UnframedBounds
#print axioms includeProjective
#print axioms includeProjective_continuous
#print axioms unframed_iff_typed
#print axioms boundaryInclusion
#print axioms boundary_identification
#print axioms unframed_iff_standard
#print axioms framed_no_fill_iff
#print axioms dropCoverOmega
#print axioms unframed_nullhomotopic
end
end MultiplicationBudget.DropUnion
