import ActualBasis481
import EscapeCohom481
import Ch4Geom.L002

/-! Pull actual chart germs to the two-sheet cover, and carry local images
to the end of a path, including an endpoint on a free edge. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
noncomputable section
set_option maxRecDepth 2000

def pivotHomeo {Q : Plane} (C : ActualPivotOpenChart Q) :
    OpenPartialHomeomorph Plane FlatLocal25 where
  toFun := C.ψ
  invFun := C.P
  source := C.V ∩ C.ψ ⁻¹' C.U
  target := C.U
  map_source' := fun _ h => h.2
  map_target' := fun z hz => ⟨C.hPV hz, by
    rw [mem_preimage, C.hleft z hz]
    exact hz⟩
  left_inv' := fun R h => C.hright R h.1
  right_inv' := C.hleft
  open_source := C.hψ.isOpen_inter_preimage C.hV C.hU
  open_target := C.hU
  continuousOn_toFun := C.hψ.mono inter_subset_left
  continuousOn_invFun := C.hP

theorem pivotHomeo_mem {Q : Plane} (C : ActualPivotOpenChart Q) :
    Q ∈ (pivotHomeo C).source := by
  apply (congrArg (fun x => x ∈ (pivotHomeo C).source) C.hQ).mp
  refine ⟨C.hPV C.hq, ?_⟩
  change C.ψ (C.P C.q) ∈ C.U
  rw [C.hleft _ C.hq]
  exact C.hq

def chartedPoint (P : Mat33) : Prop :=
  ∃ Q : Plane, Q.val = P ∧
    (Escapes lowerDrop Q ∨ Q ∉ lowerDrop ∧ Nonempty (ActualPivotOpenChart Q))

theorem lower_closed : IsClosed (lowerDrop : Set Plane) :=
  isCompact_DropLocusUnion.isClosed.preimage continuous_subtypeVal

theorem upper_closed : IsClosed (upperDrop : Set SheetSpace) :=
  lower_closed.preimage basePlane_continuous

theorem localTwisted_near (z : SheetSpace) (h : chartedPoint (basePlane z).val) :
    ∀ᶠ w in 𝓝 z, localTwisted z = localTwisted w := by
  obtain ⟨Q, hQ, h⟩ := h
  have he : Q = basePlane z := Subtype.ext hQ
  rw [he] at h
  rcases h with h | ⟨hd, ⟨C⟩⟩
  · have hu : Escapes upperDrop z := lift_escapes basePlane_isCoveringMap h
    have : CompactSpace SheetSpace := compact_sheetSpace
    filter_upwards [escapes_near hu] with w hw
    exact (hu.image_zero projectTwisted).trans (hw.image_zero projectTwisted).symm
  · obtain ⟨f, hf, hfp⟩ := basePlane_isCoveringMap.isLocalHomeomorph z
    have hz : z ∈ (f.trans (pivotHomeo C)).source := by
      refine ⟨hf, ?_⟩
      change f z ∈ (pivotHomeo C).source
      rw [← hfp]
      exact pivotHomeo_mem C
    exact localImage_near projectTwisted upper_closed (x := z) hd _ hz

theorem localTwisted_path (z : SheetSpace) (y : Mat33)
    (h : JoinedIn {P | chartedPoint P} (basePlane z).val y) :
    ∃ w : SheetSpace, (basePlane w).val = y ∧ localTwisted z = localTwisted w := by
  obtain ⟨γ, hg⟩ := h
  have hmem (t) : γ t ∈ OmegaUnion := by
    obtain ⟨Q,hQ,_⟩ := hg t
    exact hQ ▸ Q.property
  let c : C(unitInterval, Plane) := ⟨fun t => ⟨γ t,hmem t⟩, γ.continuous.subtype_mk _⟩
  have hs : c 0 = basePlane z := Subtype.ext γ.source
  let g := basePlane_isCoveringMap.liftPath c z hs
  have hg0 : g 0 = z := basePlane_isCoveringMap.liftPath_zero c z hs
  have hgc (t : unitInterval) : (basePlane (g t)).val = γ t :=
    congrArg Subtype.val (congrFun (basePlane_isCoveringMap.liftPath_lifts c z hs) t)
  refine ⟨g 1, (hgc 1).trans γ.target, ?_⟩
  have hreg : IsPreconnected (range g) := isPreconnected_range g.continuous
  refine hreg.induction₂ (fun a b => localTwisted a = localTwisted b) ?_
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm)
    ⟨0, hg0⟩ ⟨1, rfl⟩
  rintro _ ⟨t,rfl⟩
  exact (localTwisted_near _ ((hgc t).symm ▸ hg t)).filter_mono nhdsWithin_le_nhds

#print axioms pivotHomeo
#print axioms pivotHomeo_mem
#print axioms chartedPoint
#print axioms lower_closed
#print axioms upper_closed
#print axioms localTwisted_near
#print axioms localTwisted_path
end
end MultiplicationBudget.DropUnion.Twisted481
