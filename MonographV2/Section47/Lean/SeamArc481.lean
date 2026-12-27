import SeamView481

/-! The two endpoints have the same physical values in both charts.
Only the common basis is used at the two crossings. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

variable (e : SeamTransitionSpace ≃L[ℝ] FlatLocal25)
    {Q : Plane} (S : ActualPivotOpenChart Q) (g : SeamView481 e S)
include g

theorem seam_track481 (t : ℝ) (p : PrefixParams)
    (r : ℝ) (hr : 0 < r)
    (arc : ∀ τ : ℝ, |τ| ≤ r →
      (transSeamEquiv (bLoopTransPack t p τ)).2 ∈ Seam24OpenDomain ∧
      seamTransitionPhysical (bLoopTransPack t p τ) ∈ bPhysicalExclusiveOrdinary) :
    Track481 (planeChart481 S) (S.P (e (bLoopTransPack t p (-r))))
      (S.P (e (bLoopTransPack t p r))) := by
  let T : Set FlatLocal25 := (fun τ : ℝ => e (bLoopTransPack t p τ)) '' Icc (-r) r
  have hT : IsPreconnected T :=
    isPreconnected_Icc.image _ (e.continuous.comp (continuous_bLoopTransPack t p)).continuousOn
  have sub : T ⊆ S.U := by
    rintro _ ⟨τ,hτ,rfl⟩
    have hh := arc τ (abs_le.mpr hτ)
    exact g.2 _ hh.1 hh.2
  have ord : ∀ z ∈ T,(S.P z).val ∈ BOrdinary := by
    rintro _ ⟨τ,hτ,rfl⟩
    rw [g.1 _ (sub ⟨τ,hτ,rfl⟩),e.symm_apply_apply]
    exact (arc τ (abs_le.mpr hτ)).2.1
  obtain ⟨a,b,c⟩ := chart_image481 S T hT sub ord
  have le : -r ≤ r := by linarith
  have left : e (bLoopTransPack t p (-r)) ∈ T := ⟨-r,⟨le_rfl,le⟩,rfl⟩
  have right : e (bLoopTransPack t p r) ∈ T := ⟨r,⟨le,le_rfl⟩,rfl⟩
  exact ⟨_,a,b,mem_image_of_mem _ left,mem_image_of_mem _ right,c⟩

theorem on_overlap481 (C : ActualPivotOpenChart Q) (h : FiniteView481 e C)
    (z : SeamTransitionSpace) (s : ℝ)
    (d : (seam24Prefix (transEarlier z)).D0_drop ≠ 0) (a : transC z 0 ≠ 0)
    (hh : (transSeamEquiv z).2 ∈ Seam24OpenDomain ∧
      seamTransitionPhysical z ∈ bPhysicalExclusiveOrdinary)
    (f : (transFiniteEquiv (actualSeamTransition z)).2 ∈ bActualFiniteSignedDomain s) :
    C.P (e (actualSeamTransition z)) = S.P (e z) ∧
    (S.P (e z)).val = seamTransitionPhysical z ∧
    ∃ A : FlatLocal25 ≃L[ℝ] FlatLocal25,
      HasFDerivAt ((planeChart481 C) ∘ (planeChart481 S).symm) A.toContinuousLinearMap
        (planeChart481 S (S.P (e z))) ∧
      LinearMap.det A.toLinearEquiv.toLinearMap = -transC z 0 := by
  have su := g.2 _ hh.1 hh.2
  have cu := h.2 _ (bActualFiniteSignedDomain_subset _ f)
    (actualFinite_signed_coordinate_model _ s f).1
  refine ⟨?_,?_,actual_switch481 e S C g.1 h.1 z d a su cu⟩
  · apply Subtype.ext
    rw [h.1 _ cu,g.1 _ su,e.symm_apply_apply,e.symm_apply_apply]
    exact actualSeamTransition_physical_eq _ d a
  rw [g.1 _ su,e.symm_apply_apply]

omit g in
theorem bridge_from_cross481 (t : ℝ) (p : PrefixParams) (τ : ℝ)
    (hpD : p.D0_drop ≠ 0) (ne : τ ≠ 0) :
    JoinedIn bFullBridgeReturn (seamTransitionPhysical (bLoopTransPack t p τ))
      (bDivisorPhysicalArc 0) := by
  let v : Fin 3 → ℝ := ![0,0,1]
  have hv : v ≠ 0 := by intro he; have hh := congrFun he 2; norm_num [v] at hh
  have hW : (0 : Fin 4 → ℝ) 2 ≠ 1/τ := Ne.symm (one_div_ne_zero ne)
  have hmem := genSeamProj_finite_retained p hpD 0 0 0 τ ne v hv 0 0 hW
  have hcenter := bFixedPrefixPhysicalRetained_reaches_bridge p hpD hmem
  have hlink := bCenteredBridge_shift_joined (-t) hcenter
  rw [bLoopTransPack_physical]
  exact hlink.trans (bFullBridge_shift_center (-t))

#print axioms seam_track481
#print axioms on_overlap481
#print axioms bridge_from_cross481
end
end MultiplicationBudget.DropUnion.Twisted481
