import FourPlaneHistories
import StructureCompetition.IsolatedGaps.Exception
/-! The four actual source rows EIGHT-FLAGS #33/#34/#50/#51 have a null
degree-56 coefficient image and empty interior. No closure claim is made. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps MeasureTheory
noncomputable section
def fourPlaneImage : Set (VectorAt 56) :=
  {x | ∃ l, LostQuarticPlane l ∧ ∃ V, GateHistory l V ∧ ∃ p : ℝ[X],
      p ∈ V ∧ p.natDegree = 56 ∧ x = fun i : Fin 57 => p.coeff i.val}

theorem four_plane_image_dependent (x : VectorAt 56) (hx : x ∈ fourPlaneImage) :
    ¬ AlgebraicIndependent ℚ x := by
  obtain ⟨l,hl,V,hv,p,hp,hd,rfl⟩ := hx
  exact four_plane_histories_no_independent_output hl hv hp hd

theorem four_plane_image_null : volume fourPlaneImage = 0 := by
  apply measure_mono_null _ (ae_iff.mp (independent_vectors 56))
  intro x hx
  exact four_plane_image_dependent x hx

theorem four_plane_image_empty_interior : interior fourPlaneImage = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,hy,hm⟩ := ((mem_closure_iff_frequently.mp
    (Measure.dense_of_ae (independent_vectors 56) x)).and_eventually
      (isOpen_interior.mem_nhds hx)).exists
  exact four_plane_image_dependent _ (interior_subset hm) hy

#print axioms four_plane_image_dependent
#print axioms four_plane_image_null
#print axioms four_plane_image_empty_interior
end
end MF25.ChapterSix.RealHistory
