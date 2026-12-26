import Prop47NativeStiefelHomology
import Prop47OriginalRawSphereBridge
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

/-- Original canonical framed sphere has injective mod-two H24 map into
real V8(Pi31), by transport of the actual native fiber proof. -/
theorem prop47_original_sphere_modTwo_injective : Function.Injective
    (prop47HMod24.map (TopCat.ofHom prop47OriginalSphereFrame)).hom := by
  have hmap:=congrArg TopCat.ofHom prop47_original_native_fiber_map
  have hh:=congrArg (fun f=>prop47HMod24.map f) hmap
  simp only [TopCat.ofHom_comp,Functor.map_comp] at hh
  have hInc:=prop47_modTwo_fiber_injective
  let L := (prop47HMod24.mapIso (TopCat.isoOfHomeo
    (X := TopCat.of DropSphere24) (Y := TopCat.of Prop47NativeFiber7)
    prop47OriginalSphereNativeFiber)).toLinearEquiv
  intro x y he
  have he' := congrArg
    (prop47HMod24.map (TopCat.ofHom prop47Frame32Homeo.toContinuousMap)).hom he
  have hc:(prop47HMod24.map (prop47p7.fiberι prop47Standard7)).hom (L x)=
      (prop47HMod24.map (prop47p7.fiberι prop47Standard7)).hom (L y):=by
    change ((prop47HMod24.map (TopCat.ofHom prop47OriginalSphereFrame)) ≫
      (prop47HMod24.map (TopCat.ofHom prop47Frame32Homeo.toContinuousMap))).hom x =
      ((prop47HMod24.map (TopCat.ofHom prop47OriginalSphereFrame)) ≫
      (prop47HMod24.map (TopCat.ofHom prop47Frame32Homeo.toContinuousMap))).hom y at he'
    rw [hh] at he'
    exact he'
  exact L.injective (hInc hc)

/-- If an actual compactified frame family can map into V8(Pi31) fixing the
literal sphere, its canonical mod-two sphere class cannot vanish there. -/
theorem prop47_original_framed_no_fill_of_retraction {Ωhat:Set (Fin 8→E32)}
    (hsphere:∀ P∈DropSphere24,sphereFrame P∈Ωhat)
    (Ψ:Ωhat→Prop47FramePi31) (hΨ:Continuous Ψ)
    (hfix:∀ P:DropSphere24,(Ψ ⟨sphereFrame P.val,hsphere _ P.property⟩).val=sphereFrame P.val):
    Function.Injective (prop47HMod24.map (TopCat.ofHom
      (⟨fun P:DropSphere24=>⟨sphereFrame P.val,hsphere _ P.property⟩,
        (prop47SphereFrame_continuous.comp continuous_subtypeVal).subtype_mk _⟩:C(DropSphere24,Ωhat)))).hom:=by
  let s:C(DropSphere24,Ωhat):=⟨fun P=>⟨sphereFrame P.val,hsphere _ P.property⟩,
    (prop47SphereFrame_continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let Ψc : C(Ωhat,Prop47FramePi31) := ⟨Ψ,hΨ⟩
  have hcomp:Ψc.comp s=prop47OriginalSphereFrame:=by
    apply ContinuousMap.ext
    intro P
    exact Subtype.ext (hfix P)
  intro x y hxy
  apply prop47_original_sphere_modTwo_injective
  have hmap:=congrArg TopCat.ofHom hcomp
  have hh:=congrArg (fun f=>prop47HMod24.map f) hmap
  simp only [TopCat.ofHom_comp,Functor.map_comp] at hh
  rw [←hh]
  exact congrArg (prop47HMod24.map (TopCat.ofHom Ψc)).hom hxy

#print axioms prop47_original_sphere_modTwo_injective
#print axioms prop47_original_framed_no_fill_of_retraction
end
end MultiplicationBudget.DropUnion
