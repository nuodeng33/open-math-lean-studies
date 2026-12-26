import Prop47OriginalRawSphereBridge
import Prop47ActualGaugeReadout
import Prop47ActualDiskBoundary
import Prop47ActualOrbitContraction
import Prop47ActualDiskFramePi31
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
namespace MultiplicationBudget.DropUnion
open Set Topology
open scoped unitInterval
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

abbrev Prop47Orthogonal8:=Matrix.unitaryGroup (Fin 8) ℝ
abbrev prop47SphereNative : C(DropSphere24,Prop47NativeFrame 8) :=
  prop47Frame32Homeo.toContinuousMap.comp prop47OriginalSphereFrame

def prop47SphereBase : DropSphere24:=prop47OriginalSphereNativeFiber.symm prop47p7Base
lemma prop47SphereNative_base:prop47SphereNative prop47SphereBase=prop47Standard8:=by
  change (prop47Frame32Homeo.toContinuousMap.comp prop47OriginalSphereFrame) prop47SphereBase=prop47Standard8
  rw [prop47_original_native_fiber_map]
  change (prop47p7.fiberι prop47Standard7).hom
    (prop47OriginalSphereNativeFiber (prop47OriginalSphereNativeFiber.symm prop47p7Base))=_
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The actual left action of orthogonal matrices on ordered native frames,
jointly continuous by its finite coordinate formula. -/
def prop47NativeAction : C(Prop47Orthogonal8 × Prop47NativeFrame 8,Prop47NativeFrame 8) where
  toFun z:=z.1 • z.2
  continuous_toFun:=by
    apply Continuous.subtype_mk
    refine continuous_pi fun i=>continuous_pi fun k=>?_
    change Continuous (fun z:Prop47Orthogonal8 × Prop47NativeFrame 8=>
      ((z.1 • z.2:Prop47NativeFrame 8).val i) k)
    simp only [coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply continuous_finsetSum
    intro j _
    have hA0:Continuous (fun z:Prop47Orthogonal8 × Prop47NativeFrame 8 => (z.1.val:Matrix (Fin 8) (Fin 8) ℝ)) :=
      (continuous_subtypeVal : Continuous (fun A:Prop47Orthogonal8 => (A.val:Matrix (Fin 8) (Fin 8) ℝ))).comp continuous_fst
    have hA:Continuous (fun z:Prop47Orthogonal8 × Prop47NativeFrame 8=>
        (z.1.val:Matrix (Fin 8) (Fin 8) ℝ) i j):=
      (continuous_apply j).comp ((continuous_apply i).comp hA0)
    have hF:Continuous (fun z:Prop47Orthogonal8 × Prop47NativeFrame 8=>z.2.val j k):=
      (continuous_apply k).comp ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd))
    exact hA.mul hF

/-- A gauge relating the literal boundary sphere to an actual disk lift
does act by precisely the coordinate formula of the native Stiefel action. -/
lemma prop47NativeGauge_exact (S F:Prop47FramePi31)
    (hp:projOfFrame F.val=projOfFrame S.val):
    (⟨prop47Gauge S.val F.val,prop47Gauge_mem_unitary S.property.1 F.property.1 hp⟩:Prop47Orthogonal8) •
      prop47Frame32Homeo S=prop47Frame32Homeo F:=by
  ext i k
  change (∑ j:Fin 8,prop47Gauge S.val F.val i j*S.val j k.castSucc)=F.val i k.castSucc
  have h:=congrFun (prop47Gauge_frame_expand S.property.1 F.property.1 hp i) k.castSucc
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h.symm

lemma prop47NativeOrbit_supported (A:Prop47Orthogonal8):
    Prop47Plane8Supported (prop47Frame32Homeo.symm (A • prop47Standard8)).val := by
  intro i k
  refine Fin.lastCases ?_ (fun j=>?_) k
  · intro _
    exact (prop47Frame32Homeo.symm (A • prop47Standard8)).property.2 i
  · intro hj
    change prop47Append32 ((A • prop47Standard8:Prop47NativeFrame 8).val i) j.castSucc=0
    simp only [prop47Append32,Fin.snoc_castSucc]
    simp only [coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro l _
    have hne:j≠Fin.castLE (show 8≤32 by decide) l:=by
      intro he
      have hh : j.val=l.val := congrArg Fin.val he
      have hjv : 8≤j.val := hj
      have hl := l.isLt
      omega
    simp [prop47Standard8,standard,hne]

/-- The fixed eight-plane orbit is genuinely nullhomotopic in V8(Pi31),
using rotation into eight disjoint coordinate directions. -/
def prop47NativeOrbitNullHomotopy (A0:Prop47Orthogonal8) :
    ContinuousMap.Homotopy
      (prop47NativeAction.comp ((ContinuousMap.id Prop47Orthogonal8).prodMk
        (ContinuousMap.const _ prop47Standard8)))
      (ContinuousMap.const _ (prop47Frame32Homeo
        ⟨prop47OrbitTarget,by
          have h:=prop47OrbitContraction_valid
            (prop47Frame32Homeo.symm (A0 • prop47Standard8)).val
            (prop47Frame32Homeo.symm (A0 • prop47Standard8)).property.1
            (prop47NativeOrbit_supported A0) 1
          rw [prop47OrbitContraction_one] at h
          exact h⟩)) := by
  -- The target frame proof can equivalently be obtained by rewriting the
  -- actual terminal rotation identity. The radial parameter is the genuine I.
  let orbit:Prop47Orthogonal8→Prop47FramePi31:=fun A=>prop47Frame32Homeo.symm (A • prop47Standard8)
  have horbit:Continuous orbit:=prop47Frame32Homeo.symm.continuous.comp
    ((prop47NativeAction.comp ((ContinuousMap.id Prop47Orthogonal8).prodMk
      (ContinuousMap.const _ prop47Standard8))).continuous)
  let H:(I × Prop47Orthogonal8)→Prop47FramePi31:=fun z=>
    ⟨prop47OrbitContraction z.1.val (orbit z.2).val,
      prop47OrbitContraction_valid _ (orbit z.2).property.1 (prop47NativeOrbit_supported z.2) _⟩
  have hc:Continuous H:=
    (prop47OrbitContraction_continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp (horbit.comp continuous_snd)))).subtype_mk _
  refine ⟨⟨prop47Frame32Homeo ∘ H,prop47Frame32Homeo.continuous.comp hc⟩,?_,?_⟩
  · intro A
    change prop47Frame32Homeo (H (0,A))=A • prop47Standard8
    have hh:H (0,A)=orbit A:=Subtype.ext (prop47OrbitContraction_zero _)
    rw [hh]
    exact prop47Frame32Homeo.apply_symm_apply _
  · intro A
    apply congrArg prop47Frame32Homeo
    apply Subtype.ext
    exact prop47OrbitContraction_one _

end
end MultiplicationBudget.DropUnion
