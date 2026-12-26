import Prop47OriginalUnframedTwist
namespace MultiplicationBudget.DropUnion
open Set Topology
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

/-- The original sphere inclusion has a nontrivial pi24 class at its
actual canonical basepoint, because the literal fiber maps isomorphically. -/
theorem prop47SphereNative_pi_nontrivial:
    ∃ a:HomotopyGroup (Fin 24) DropSphere24 prop47SphereBase,
      HomotopyGroup.map prop47SphereNative prop47SphereNative_base a≠1 := by
  have hbase : prop47OriginalSphereNativeFiber prop47SphereBase = prop47p7Base :=
    prop47OriginalSphereNativeFiber.apply_symm_apply prop47p7Base
  let e : HomotopyGroup (Fin 24) DropSphere24 prop47SphereBase ≃* HomotopyGroup (Fin 24) Prop47NativeFiber7 prop47p7Base :=
    HomotopyGroup.homeomorphMulEquivOfEq (N:=Fin 24) prop47OriginalSphereNativeFiber hbase
  obtain ⟨b,hb⟩ : ∃ b : HomotopyGroup (Fin 24) Prop47NativeFiber7 prop47p7Base, b ≠ 1 := by
    let f : HomotopyGroup (Fin 24) Prop47NativeFiber7 prop47p7Base ≃ ℤ :=
      Additive.ofMul.trans prop47PiFiber7Z.toEquiv
    obtain ⟨i,hi⟩ := exists_ne (f 1)
    exact ⟨f.symm i, fun h => hi ((f.apply_symm_apply i).symm.trans (congrArg f h))⟩
  let a : HomotopyGroup (Fin 24) DropSphere24 prop47SphereBase := e.symm b
  refine ⟨a,?_⟩
  intro ha
  have hc:HomotopyGroup.map prop47SphereNative prop47SphereNative_base a=
      prop47PiInclude7 b:=by
    have hmap : prop47SphereNative = (prop47p7.fiberι prop47Standard7).hom.comp prop47OriginalSphereNativeFiber.toContinuousMap := prop47_original_native_fiber_map
    have hf : (prop47p7.fiberι prop47Standard7).hom prop47p7Base=prop47Standard8 := TopCat.Hom.fiberι_apply prop47p7 prop47Standard7 prop47p7Base
    have hs : prop47OriginalSphereNativeFiber.toContinuousMap prop47SphereBase=prop47p7Base := hbase
    calc
      _ = HomotopyGroup.map ((prop47p7.fiberι prop47Standard7).hom.comp prop47OriginalSphereNativeFiber.toContinuousMap) (by simp [hs,hf]) a := HomotopyGroup.map_congr hmap _ _ a
      _ = HomotopyGroup.map (prop47p7.fiberι prop47Standard7).hom hf (HomotopyGroup.map prop47OriginalSphereNativeFiber.toContinuousMap hs a) := (HomotopyGroup.map_comp_apply _ hf _ hs a).symm
      _ = prop47PiInclude7 b := by
        change prop47PiInclude7 (e a)=prop47PiInclude7 b
        exact congrArg prop47PiInclude7 (e.apply_symm_apply b)
  rw [hc,←prop47PiInclude7.map_one] at ha
  exact hb (prop47PiInclude7.injective ha)

/-- Fixed orthogonal change of ordered frame is an actual homeomorphism. -/
def prop47NativeGaugeHomeo (A:Prop47Orthogonal8):Prop47NativeFrame 8 ≃ₜ Prop47NativeFrame 8 where
  toFun F:=A • F
  invFun F:=A⁻¹ • F
  left_inv F:=by
    change A⁻¹ • (A • F) = F
    rw [←mul_smul,inv_mul_cancel,one_smul]
  right_inv F:=by
    change A • (A⁻¹ • F) = F
    rw [←mul_smul,mul_inv_cancel,one_smul]
  continuous_toFun:=continuous_const_smul A
  continuous_invFun:=continuous_const_smul A⁻¹

/-- Twisting the actual canonical boundary by ANY actual continuous
orthogonal gauge cannot make the frame map nullhomotopic. On pi24 the
product splits into an orbit term (explicitly null) and a homeomorphic
translate of the canonical sphere, which remains nontrivial. -/
theorem prop47GaugeTwist_not_null (g:C(DropSphere24,Prop47Orthogonal8)):
    ¬ (prop47NativeAction.comp (g.prodMk prop47SphereNative)).Nullhomotopic:=by
  intro hn
  obtain ⟨a,ha⟩:=prop47SphereNative_pi_nontrivial
  let A:=g prop47SphereBase
  let V:=prop47Standard8
  let b : HomotopyGroup (Fin 24) Prop47Orthogonal8 A := HomotopyGroup.map g (rfl:g prop47SphereBase=A) a
  let c : HomotopyGroup (Fin 24) (Prop47NativeFrame 8) V := HomotopyGroup.map prop47SphereNative prop47SphereNative_base a
  let jG:C(Prop47Orthogonal8,Prop47Orthogonal8 × Prop47NativeFrame 8):=
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ V)
  let jV:C(Prop47NativeFrame 8,Prop47Orthogonal8 × Prop47NativeFrame 8):=
    (ContinuousMap.const _ A).prodMk (ContinuousMap.id _)
  let jGbase:jG A=(A,V):=rfl
  let jVbase:jV V=(A,V):=rfl
  let hAct:prop47NativeAction (A,V)=A • V:=rfl
  have hG:HomotopyGroup.map jG jGbase b=
      HomotopyGroup.prod b (1:HomotopyGroup (Fin 24) (Prop47NativeFrame 8) V):=by
    exact (HomotopyGroup.map_prodMk (ContinuousMap.id Prop47Orthogonal8) (ContinuousMap.const Prop47Orthogonal8 V) rfl rfl b).trans
      (congrArg₂ HomotopyGroup.prod (HomotopyGroup.map_id_apply b) (HomotopyGroup.map_continuousMap_const_apply_eq_one V rfl b))
  have hV:HomotopyGroup.map jV jVbase c=
      HomotopyGroup.prod (1:HomotopyGroup (Fin 24) Prop47Orthogonal8 A) c:=by
    exact (HomotopyGroup.map_prodMk (ContinuousMap.const (Prop47NativeFrame 8) A) (ContinuousMap.id (Prop47NativeFrame 8)) rfl rfl c).trans
      (congrArg₂ HomotopyGroup.prod (HomotopyGroup.map_continuousMap_const_apply_eq_one A rfl c) (HomotopyGroup.map_id_apply c))
  have hPair : (g.prodMk prop47SphereNative) prop47SphereBase=(A,V) := Prod.ext rfl prop47SphereNative_base
  have hab:HomotopyGroup.map (g.prodMk prop47SphereNative) hPair a=
      HomotopyGroup.map jG jGbase b * HomotopyGroup.map jV jVbase c:=by
    exact (HomotopyGroup.map_prodMk g prop47SphereNative (rfl:g prop47SphereBase=A) prop47SphereNative_base a).trans (by rw [hG,hV,←HomotopyGroup.prod_mul,mul_one,one_mul])
  have hOrbit:(prop47NativeAction.comp jG).Nullhomotopic:=
    ⟨_,⟨prop47NativeOrbitNullHomotopy A⟩⟩
  have hb:HomotopyGroup.map prop47NativeAction hAct
      (HomotopyGroup.map jG jGbase b)=1:=by
    rw [HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_eq_one_of_nullhomotopic hOrbit _ b
  have hc:HomotopyGroup.map prop47NativeAction hAct
      (HomotopyGroup.map jV jVbase c)≠1:=by
    rw [HomotopyGroup.map_comp_apply]
    let E:=HomotopyGroup.homeomorphMulEquiv (N:=Fin 24) (prop47NativeGaugeHomeo A) V
    change E c≠1
    intro he
    exact ha (E.injective (he.trans E.map_one.symm))
  have hz:HomotopyGroup.map prop47NativeAction hAct
      (HomotopyGroup.map (g.prodMk prop47SphereNative)
        hPair a)=1:=by
    rw [HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_eq_one_of_nullhomotopic hn _ a
  rw [hab,HomotopyGroup.map_mul,hb,one_mul] at hz
  exact hc hz

#print axioms prop47SphereNative_pi_nontrivial
#print axioms prop47NativeGaugeHomeo
#print axioms prop47GaugeTwist_not_null
end
end MultiplicationBudget.DropUnion
