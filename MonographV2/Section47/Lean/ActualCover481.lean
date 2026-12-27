import TwistedCovering481
import Exterior481

/-! The double cover over the original compact space of actual projectors. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Topology Function
noncomputable section

theorem continuous_wedge : Continuous wedge := by
  apply continuous_pi
  intro J
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply (J j)).comp (continuous_apply i)

def frameToSheet (F : ↥OmegaHatUnion) : SheetSpace :=
  ⟨(⟨projOfFrame F.val, F.property.2⟩, wedge F.val), F.val, F.property.1, rfl, rfl⟩

theorem frameToSheet_continuous : Continuous frameToSheet := by
  have hv : Continuous fun F : ↥OmegaHatUnion =>
      (⟨projOfFrame F.val, F.property.2⟩ : Plane) :=
    (cont_projOfFrame.comp continuous_subtypeVal).subtype_mk _
  exact (hv.prodMk (continuous_wedge.comp continuous_subtypeVal)).subtype_mk _

theorem frameToSheet_surjective : Surjective frameToSheet := by
  intro z
  obtain ⟨F, hF, hp, hw⟩ := z.property
  have hm : projOfFrame F ∈ OmegaUnion := hp.symm ▸ z.val.1.property
  refine ⟨⟨F, hF, hm⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
  · exact hp
  · exact hw

theorem compact_sheetSpace : CompactSpace SheetSpace := by
  have h : IsCompact OmegaHatUnion :=
    isCompact_stiefel8.inter_right (isCompact_OmegaUnion.isClosed.preimage cont_projOfFrame)
  letI : CompactSpace ↥OmegaHatUnion := isCompact_iff_compactSpace.mp h
  have hu : IsCompact (range frameToSheet) := isCompact_range frameToSheet_continuous
  rw [frameToSheet_surjective.range_eq] at hu
  exact ⟨hu⟩

def basePlane (z : SheetSpace) : Plane := z.val.1

theorem basePlane_continuous : Continuous basePlane :=
  continuous_subtypeVal.fst

theorem basePlane_surjective : Surjective basePlane := sheet_exists

theorem basePlane_isCoveringMap : IsCoveringMap basePlane := by
  letI : CompactSpace SheetSpace := compact_sheetSpace
  exact covering_of_free_swap basePlane basePlane_continuous basePlane_surjective
    otherSheet otherSheet_continuous otherSheet_ne (fun _ => rfl)
    (fun _ _ h => sheet_fiber h)

theorem basePlane_exactly_two (W : Plane) :
    ∃ z w : SheetSpace, z ≠ w ∧ ∀ y, basePlane y = W ↔ y = z ∨ y = w := by
  obtain ⟨z, hz⟩ := basePlane_surjective W
  refine ⟨z, otherSheet z, Ne.symm (otherSheet_ne z), fun y => ?_⟩
  constructor
  · intro h
    exact sheet_fiber (h.trans hz.symm)
  · rintro (rfl|rfl)
    · exact hz
    · exact hz

#print axioms continuous_wedge
#print axioms frameToSheet
#print axioms frameToSheet_continuous
#print axioms frameToSheet_surjective
#print axioms compact_sheetSpace
#print axioms basePlane
#print axioms basePlane_continuous
#print axioms basePlane_surjective
#print axioms basePlane_isCoveringMap
#print axioms basePlane_exactly_two
end
end MultiplicationBudget.DropUnion.Twisted481
