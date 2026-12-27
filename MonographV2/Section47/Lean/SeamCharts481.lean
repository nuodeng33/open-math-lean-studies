import Seam481
import Ch4Geom.L007
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Restrict the physical inverse charts to their true common ranges.
The derivative below is computed on the open overlaps in the union. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

def planeChart481 {Q : Plane} (C : ActualPivotOpenChart Q) :
    OpenPartialHomeomorph Plane FlatLocal25 where
  toFun := C.ψ
  invFun := C.P
  source := C.V ∩ C.ψ ⁻¹' C.U
  target := C.U
  map_source' _ h := h.2
  map_target' z h := ⟨C.hPV h,show C.ψ (C.P z) ∈ C.U by rwa [C.hleft z h]⟩
  left_inv' z h := C.hright z h.1
  right_inv' z h := C.hleft z h
  open_source := C.hψ.isOpen_inter_preimage C.hV C.hU
  open_target := C.hU
  continuousOn_toFun := C.hψ.mono inter_subset_left
  continuousOn_invFun := C.hP

def commonBasis481 : SeamTransitionSpace ≃L[ℝ] FlatLocal25 :=
  transSeamEquiv.trans divisorFullFlat

theorem chart_image481 {Q : Plane} (C : ActualPivotOpenChart Q)
    (D : Set FlatLocal25) (d : IsPreconnected D) (sub : D ⊆ C.U)
    (ord : ∀ z ∈ D, (C.P z).val ∈ BOrdinary) :
    IsPreconnected (C.P '' D) ∧ C.P '' D ⊆ (planeChart481 C).source ∧
    ∀ x ∈ C.P '' D, x.val ∈ BOrdinary := by
  refine ⟨d.image _ (C.hP.mono sub),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (planeChart481 C).map_target (sub hz)
  rintro _ ⟨z,hz,rfl⟩
  exact ord z hz

theorem seam_differential481 (e : SeamTransitionSpace ≃L[ℝ] FlatLocal25)
    (z : SeamTransitionSpace) (hd : (seam24Prefix (transEarlier z)).D0_drop ≠ 0)
    (ht : transC z 0 ≠ 0) :
    ∃ A : FlatLocal25 ≃L[ℝ] FlatLocal25,
      HasFDerivAt (fun u => e (actualSeamTransition (e.symm u))) A.toContinuousLinearMap (e z) ∧
      LinearMap.det A.toLinearEquiv.toLinearMap = -transC z 0 := by
  obtain ⟨D,dd,de⟩ := actualSeamDerivative_equiv z hd ht
  let T := e.symm.trans (D.trans e)
  refine ⟨T,?_,?_⟩
  · have d : HasFDerivAt actualSeamTransition D.toContinuousLinearMap (e.symm (e z)) := by
      rwa [e.symm_apply_apply]
    have a := d.comp (e z) e.symm.toContinuousLinearMap.hasFDerivAt
    exact e.toContinuousLinearMap.hasFDerivAt.comp (e z) a
  have g : T.toLinearEquiv.toLinearMap =
      (e.toLinearEquiv : SeamTransitionSpace →ₗ[ℝ] FlatLocal25) ∘ₗ D.toLinearEquiv.toLinearMap ∘ₗ
      (e.toLinearEquiv.symm : FlatLocal25 →ₗ[ℝ] SeamTransitionSpace) := by
    ext u i
    rfl
  rw [g]
  exact (LinearMap.det_conj D.toLinearEquiv.toLinearMap e.toLinearEquiv).trans de

theorem actual_switch481 (e : SeamTransitionSpace ≃L[ℝ] FlatLocal25)
    {Q : Plane} (S C : ActualPivotOpenChart Q)
    (hs : ∀ v ∈ S.U, (S.P v).val = seamTransitionPhysical (e.symm v))
    (hc : ∀ v ∈ C.U, (C.P v).val = finiteTransitionPhysical (e.symm v))
    (z : SeamTransitionSpace) (hd : (seam24Prefix (transEarlier z)).D0_drop ≠ 0)
    (ht : transC z 0 ≠ 0) (hu : e z ∈ S.U) (hv : e (actualSeamTransition z) ∈ C.U) :
    ∃ A : FlatLocal25 ≃L[ℝ] FlatLocal25,
      HasFDerivAt ((planeChart481 C) ∘ (planeChart481 S).symm) A.toContinuousLinearMap
        (planeChart481 S (S.P (e z))) ∧
      LinearMap.det A.toLinearEquiv.toLinearMap = -transC z 0 := by
  obtain ⟨A,d,det⟩ := seam_differential481 e z hd ht
  refine ⟨A,?_,det⟩
  change HasFDerivAt (C.ψ ∘ S.P) _ (S.ψ (S.P (e z)))
  rw [S.hleft _ hu]
  apply d.congr_of_eventuallyEq
  have hp (a : SeamTransitionSpace) :
      seam24Prefix (transEarlier a) = prefixCoords (transPrefix a) := by
    unfold transEarlier transPrefix
    rw [seamPack_prefix]
  have cont : Continuous fun a : SeamTransitionSpace => (seam24Prefix (transEarlier a)).D0_drop := by
    simp_rw [hp]
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
      prefixCoords transPrefix transR
    fun_prop
  have v : ∀ᶠ u in 𝓝 (e z), e (actualSeamTransition (e.symm u)) ∈ C.U := by
    apply d.continuousAt
    exact C.hU.mem_nhds (by simpa only [e.symm_apply_apply] using hv)
  have hdp : ∀ᶠ u in 𝓝 (e z), (seam24Prefix (transEarlier (e.symm u))).D0_drop ≠ 0 :=
    (cont.comp e.symm.continuous).continuousAt.eventually_ne (by simpa using hd)
  have htp : ∀ᶠ u in 𝓝 (e z), transC (e.symm u) 0 ≠ 0 := by
    have cc : Continuous (fun a : SeamTransitionSpace => transC a 0) := continuous_apply _
    exact (cc.comp e.symm.continuous).continuousAt.eventually_ne (by simpa using ht)
  filter_upwards [S.hU.mem_nhds hu,v,hdp,htp] with u us uc ud ut
  have eq : S.P u = C.P (e (actualSeamTransition (e.symm u))) := by
    apply Subtype.ext
    rw [hs _ us,hc _ uc,e.symm_apply_apply,actualSeamTransition_physical_eq _ ud ut]
  rw [Function.comp_apply,eq,C.hleft _ uc]

#print axioms planeChart481
#print axioms chart_image481
#print axioms seam_differential481
#print axioms actual_switch481
end
end MultiplicationBudget.DropUnion.Twisted481
