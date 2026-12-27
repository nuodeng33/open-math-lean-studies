import SeamCharts481

/-! Both actual charts are chosen once at the initial point. Each
covers the entire path used for it, in a common choice of basis. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

variable (e : SeamTransitionSpace ≃L[ℝ] FlatLocal25)

def SeamView481 {Q : Plane} (S : ActualPivotOpenChart Q) : Prop :=
  (∀ z ∈ S.U, (S.P z).val = seamTransitionPhysical (e.symm z)) ∧
    ∀ v : SeamTransitionSpace, (transSeamEquiv v).2 ∈ Seam24OpenDomain →
      seamTransitionPhysical v ∈ bPhysicalExclusiveOrdinary → e v ∈ S.U

def FiniteView481 {Q : Plane} (C : ActualPivotOpenChart Q) : Prop :=
  (∀ z ∈ C.U, (C.P z).val = finiteTransitionPhysical (e.symm z)) ∧
    ∀ v : SeamTransitionSpace, (transFiniteEquiv v).2 ∈ Finite24Domain →
      finiteTransitionPhysical v ∈ bPhysicalExclusiveOrdinary → e v ∈ C.U

theorem seam_view481 (Q : Plane) (w : SeamTransitionSpace)
    (h : seamTransitionPhysical w = Q.val) (hw : (transSeamEquiv w).2 ∈ Seam24OpenDomain)
    (hq : Q.val ∈ bPhysicalExclusiveOrdinary) :
    ∃ S : ActualPivotOpenChart Q, SeamView481 e S := by
  let z : ℝ × Seam24OpenDomain := ((transSeamEquiv w).1,⟨(transSeamEquiv w).2,hw⟩)
  have hz : (seam25RelativeHomeo z).val.val = Q.val := by
    rw [seam25RelativeHomeo_actual]
    exact (transSeamEquiv_physical w).trans h
  have m : (⟨Q.val,hq.1⟩:BOrdinary) ∈ Seam25RelativeRange := by
    have hh : (seam25RelativeHomeo z).val = ⟨Q.val,hq.1⟩ := Subtype.ext hz
    exact hh ▸ (seam25RelativeHomeo z).property
  obtain ⟨S,_,r⟩ := actualSeam_common_chart e Q hq m
  exact ⟨S,r⟩

theorem finite_view481 (Q : Plane) (v : SeamTransitionSpace)
    (h : finiteTransitionPhysical v = Q.val) (hv : (transFiniteEquiv v).2 ∈ Finite24Domain)
    (hq : Q.val ∈ bPhysicalExclusiveOrdinary) :
    ∃ C : ActualPivotOpenChart Q, FiniteView481 e C := by
  let a : Finite24Domain := ⟨(transFiniteEquiv v).2,hv⟩
  let p : BCenteredOrdinary := Classical.choose (finite24_forward_centered a)
  have hp : p.val.val = finite24Forward a := Classical.choose_spec (finite24_forward_centered a)
  have hm : p ∈ Finite24Range := by
    change finiteInverseGuard p.val.val
    rw [hp]
    exact finite24_forward_guard a
  have m : (⟨Q.val,hq.1⟩:BOrdinary) ∈ Finite25RelativeRange := by
    refine ⟨((transFiniteEquiv v).1,p),⟨mem_univ _,hm⟩,?_⟩
    apply Subtype.ext
    change affineSpaceProj (-(transFiniteEquiv v).1) p.val.val=Q.val
    rw [hp,transFiniteEquiv_physical,h]
  obtain ⟨C,_,r⟩ := actualFinite_common_chart e Q hq m
  exact ⟨C,r⟩

def Track481 (φ : OpenPartialHomeomorph Plane FlatLocal25) (x y : Plane) : Prop :=
  ∃ D : Set Plane, IsPreconnected D ∧ D ⊆ φ.source ∧ x ∈ D ∧ y ∈ D ∧
    ∀ z ∈ D, z.val ∈ BOrdinary

theorem finite_track481 {Q : Plane} (C : ActualPivotOpenChart Q) (h : FiniteView481 e C)
    (s : ℝ) (hs : s ≠ 0) (x y : SeamTransitionSpace)
    (hx : (transFiniteEquiv x).2 ∈ bActualFiniteSignedDomain s)
    (hy : (transFiniteEquiv y).2 ∈ bActualFiniteSignedDomain s) :
    Track481 (planeChart481 C) (C.P (e x)) (C.P (e y)) := by
  let E : (ℝ × BFinite24) ≃L[ℝ] FlatLocal25 := transFiniteEquiv.symm.trans e
  let D := (univ : Set ℝ) ×ˢ bActualFiniteSignedDomain s
  let T := E '' D
  have conn : IsPathConnected D :=
    isPathConnected_univ.prod (bActualFiniteSignedDomain_pathConnected s hs)
  have ct : IsPreconnected T := conn.isConnected.isPreconnected.image E E.continuous.continuousOn
  have rep (z : FlatLocal25) (hz : z ∈ T) :
      (transFiniteEquiv (e.symm z)).2 ∈ bActualFiniteSignedDomain s := by
    obtain ⟨a,ha,rfl⟩ := hz
    have eq : transFiniteEquiv (e.symm (E a)) = a := by
      change transFiniteEquiv (e.symm (e (transFiniteEquiv.symm a))) = a
      rw [e.symm_apply_apply,transFiniteEquiv.apply_symm_apply]
    rw [eq]
    exact ha.2
  have sub : T ⊆ C.U := by
    intro z hz
    have v := rep z hz
    have t := h.2 _ (bActualFiniteSignedDomain_subset s v) (actualFinite_signed_coordinate_model _ s v).1
    rwa [e.apply_symm_apply] at t
  have reg (z : FlatLocal25) (hz : z ∈ T) : (C.P z).val ∈ BOrdinary := by
    rw [h.1 z (sub hz)]
    exact (actualFinite_signed_coordinate_model _ s (rep z hz)).1.1
  have inT (v : SeamTransitionSpace) (hv : (transFiniteEquiv v).2 ∈ bActualFiniteSignedDomain s) :
      e v ∈ T :=
    ⟨transFiniteEquiv v,⟨mem_univ _,hv⟩,congrArg e (transFiniteEquiv.symm_apply_apply v)⟩
  obtain ⟨c,a,b⟩ := chart_image481 C T ct sub reg
  exact ⟨_,c,a,mem_image_of_mem _ (inT x hx),mem_image_of_mem _ (inT y hy),b⟩

#print axioms seam_view481
#print axioms finite_view481
#print axioms finite_track481
end
end MultiplicationBudget.DropUnion.Twisted481
