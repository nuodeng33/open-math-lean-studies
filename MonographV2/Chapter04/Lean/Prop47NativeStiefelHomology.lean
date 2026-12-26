import Prop47NativeStiefelSphere
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import Ch4.Primitive
import TauCeti.AlgebraicTopology.Singular.Sphere
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

/-- The last-vector fiber has nonzero mod-two homological image, not merely
nonzero homotopy class. Integral Hurewicz gives a primitive class, and the
actual coefficient-sequence kernel theorem proves that it survives mod two. -/
theorem prop47_modTwo_fiber_nonzero:
    (prop47HMod24.map (prop47p7.fiberι prop47Standard7)).hom≠0:=by
  let hF:=HomotopyGroup.hurewiczUliftAddEquiv (n:=22) prop47Fiber7_connected
  let hV:=HomotopyGroup.hurewiczUliftAddEquiv (n:=22) prop47Stiefel8_connected
  let a:=prop47PiFiber7Z.symm 1
  let u:=hF a
  let v:=hV (prop47PiInclude7.toAdditive a)
  let ez:=hV.symm.trans (prop47PiInclude7.toAdditive.symm.trans prop47PiFiber7Z)
  have hz:ez v=1:=by simp [ez,v,a]
  have hm:(prop47HInt24.map (prop47p7.fiberι prop47Standard7)).hom u=v:=by
    exact HomotopyGroup.hurewiczUliftAddEquiv_naturality (n:=22)
        prop47Fiber7_connected prop47Stiefel8_connected
        (prop47p7.fiberι prop47Standard7).hom
        (TopCat.Hom.fiberι_apply prop47p7 prop47Standard7 prop47p7Base) a
  refine prop47_modTwo_of_primitive (prop47p7.fiberι prop47Standard7) u ez.toAddMonoidHom ?_
  rw [hm]
  exact hz

/-- The actual last-vector fiber is a 24-sphere, so its mod-two class has a
unique nonzero element. Nonzero image of one class therefore gives the
original fundamental-class no-fill property for every nonzero source class. -/
theorem prop47_modTwo_fiber_injective : Function.Injective
    (prop47HMod24.map (prop47p7.fiberι prop47Standard7)).hom := by
  let m := (prop47HMod24.map (prop47p7.fiberι prop47Standard7)).hom
  change Function.Injective m
  suffices zero_kernel : ∀ x, m x = 0 → x = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (zero_kernel (x-y) (by rw [map_sub,hxy,sub_self]))
  intro x hx
  by_contra hx0
  obtain ⟨u,hu⟩ : ∃ u, m u≠0 := by
    by_contra! h
    apply prop47_modTwo_fiber_nonzero
    apply LinearMap.ext
    exact h
  have hu0:u≠0:=by
    intro hh
    rw [hh,map_zero] at hu
    exact hu rfl
  let L := (prop47Fiber7Sphere.toHomotopyEquiv.singularHomologySphereIso
    (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) (n:=24) (by simp) (by decide)).toLinearEquiv
  have hX : (L x).down≠0 := by
    intro he
    apply hx0
    apply L.injective
    rw [map_zero]
    exact ULift.ext he
  have hU : (L u).down≠0 := by
    intro he
    apply hu0
    apply L.injective
    rw [map_zero]
    exact ULift.ext he
  have hUnique : ∀ a b:ZMod 2,a≠0→b≠0→a=b := by decide
  have heq:x=u:=L.injective (ULift.ext (hUnique _ _ hX hU))
  exact hu (heq ▸ hx)

#print axioms prop47_modTwo_fiber_nonzero
#print axioms prop47_modTwo_fiber_injective
end
end MultiplicationBudget.DropUnion
