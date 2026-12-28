import OrderedDegreeEven
import OrderedPlaneSection
import EvenConsequences

/-! The ordered parity computation applies to the actual closed union.
The sphere is considered once with its frame, and once with only its plane.
No single target outside the three images is asserted. -/
namespace MultiplicationBudget.DropUnion
open BReflection.Semilinear CategoryTheory AlgebraicTopology

set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

theorem common_even_counts : CommonEvenCounts :=
  common_even_counts_of_degree ordered_B_degree_even

theorem no_generic_odd_counts : ¬OddComplexDegree ∧ ¬CommonOddCounts :=
  no_common_odd_counts_of_degree ordered_B_degree_even

theorem actual_frame_injection :
    Function.Injective (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom :=
  framed_injective_of_degree ordered_B_degree_even

theorem actual_no_extension :
    ¬∃ F : C(Prop47Disk25, OmegaUnion), ∀ u : DegreeDrop.Unit24,
      F (boundaryInclusion u) =
        includeProjective (DegreeDrop.doubleCover (DegreeDrop.sphereHomeo u)) :=
  no_standard_extension_of_degree ordered_B_degree_even

theorem no_actual_fillings : ¬FramedBounds ∧ ¬UnframedBounds :=
  even_obstruction ordered_B_degree_even

theorem generic_B_plane_count_even {p : E32} (hp : p ∈ GenericPlaneTargets) :
    Even (Nat.card (BPlanesThrough p)) :=
  generic_B_even_of_degree ordered_B_degree_even hp

theorem actual_relative_section :
    ∃ w : FlatActualUnionPoint → E32, Continuous w ∧
      (∀ R, matVec33 R.val (w R) = 0) ∧
      (∀ R, R.val ∈ Gr8Pi31 → w R = e32) ∧
      ∀ R, w R ≠ 0 :=
  nonvanishing_section_of_degree ordered_B_degree_even

theorem actual_compatible_rotation :
    ∃ u : Mat33 → E32, ContinuousOn u OmegaUnion ∧
      (∀ P ∈ OmegaUnion, normSq33 (u P) = 1) ∧
      (∀ P ∈ OmegaUnion, matVec33 P (u P) = 0) ∧
      (∀ P ∈ OmegaUnion, P ∈ Gr8Pi31 → u P = e32) ∧ CompatibleRotation u :=
  even_B_compatible_rotation ordered_B_degree_even

#print axioms common_even_counts
#print axioms no_generic_odd_counts
#print axioms actual_frame_injection
#print axioms actual_no_extension
#print axioms no_actual_fillings
#print axioms generic_B_plane_count_even
#print axioms actual_relative_section
#print axioms actual_compatible_rotation
end MultiplicationBudget.DropUnion
