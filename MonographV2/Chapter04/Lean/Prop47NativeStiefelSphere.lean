import Prop47NativeStiefelPi24
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

abbrev Prop47NativeFiber7:=prop47p7.fiber prop47Standard7
abbrev Prop47Sphere25:=Metric.sphere (0:EuclideanSpace ℝ (Fin 25)) 1

def prop47Fiber7Sphere : Prop47NativeFiber7 ≃ₜ Prop47Sphere25 :=
  ((Homeomorph.refl _).subtype fun _=>Iff.rfl).trans (forgetLastFiberSphere prop47Standard7)

lemma prop47Fiber7_connected (k:ℕ) (hk:k<24):
    Subsingleton (HomotopyGroup (Fin k) Prop47NativeFiber7 prop47p7Base) := by
  let : Subsingleton (HomotopyGroup (Fin k) Prop47Sphere25 (prop47Fiber7Sphere prop47p7Base)):=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (E:=EuclideanSpace ℝ (Fin 25)) (n:=24)
      (by simp) (N:=Fin k) (by simpa using hk) _
  exact (HomotopyGroup.homeomorphEquiv prop47Fiber7Sphere prop47p7Base).subsingleton

lemma prop47Stiefel8_connected (k:ℕ) (hk:k<24):
    Subsingleton (HomotopyGroup (Fin k) (Prop47NativeFrame 8) prop47Standard8) :=
  subsingleton_homotopyGroup_real (by simp;omega) prop47Standard8

def prop47PiFiber7Z : Additive (HomotopyGroup (Fin 24) Prop47NativeFiber7 prop47p7Base) ≃+ ℤ :=
  (HomotopyGroup.homeomorphMulEquiv prop47Fiber7Sphere prop47p7Base).toAdditive.trans
    (TauCeti.homotopyGroupSphereAddEquivOfFinrankEq (n:=22)
      (E:=EuclideanSpace ℝ (Fin 25)) (by simp) (prop47Fiber7Sphere prop47p7Base))

def prop47PiInclude7 : HomotopyGroup (Fin 24) Prop47NativeFiber7 prop47p7Base ≃*
    HomotopyGroup (Fin 24) (Prop47NativeFrame 8) prop47Standard8:=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N:=Fin 24) (prop47p7.fiberι prop47Standard7).hom
    (TopCat.Hom.fiberι_apply prop47p7 prop47Standard7 prop47p7Base)) prop47_pi24_fiber_bijective

#print axioms prop47Fiber7Sphere
#print axioms prop47Fiber7_connected
#print axioms prop47Stiefel8_connected
#print axioms prop47PiFiber7Z
#print axioms prop47PiInclude7
end
end MultiplicationBudget.DropUnion
