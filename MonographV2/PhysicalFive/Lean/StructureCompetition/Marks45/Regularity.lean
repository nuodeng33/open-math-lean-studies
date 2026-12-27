module

public import StructureCompetition.Marks45.OrderedDerivative

/-!
# Regularity is invariant under the interpolation coordinates

NIL-SECANT-44-CHECK.md §1. A regular differential is taken in the full
parameter space. Composition with the ordered positions preserves
regularity in both directions.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

def Regular {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : E → B) (x : E) : Prop :=
  ∃ L : E ≃L[ℝ] B, HasFDerivAt f L.toContinuousLinearMap x

variable {z : Chart} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem ordered_hasDeriv (h : 0 < discriminant z) :
    HasFDerivAt ordered (positionDerivative z h).toContinuousLinearMap z :=
  ((ordered_smooth h).differentiableAt (by simp)).hasFDerivAt

theorem forget_hasDeriv (h : 0 < discriminant z) :
    HasFDerivAt forget (positionDerivative z h).symm.toContinuousLinearMap (ordered z) :=
  ((forget_smooth (ordered_ascending h)).differentiableAt (by simp)).hasFDerivAt

theorem regular_change (h : 0 < discriminant z) (f : Chart → B) :
    Regular f z ↔ Regular (f ∘ forget) (ordered z) := by
  constructor
  · rintro ⟨L,hL⟩
    have he : HasFDerivAt f L.toContinuousLinearMap (forget (ordered z)) := by
      rw [forget_ordered h]
      exact hL
    exact ⟨(positionDerivative z h).symm.trans L,he.comp (ordered z) (forget_hasDeriv h)⟩
  rintro ⟨L,hL⟩
  have he : f =ᶠ[𝓝 z] (f ∘ forget) ∘ ordered :=
    (distinct_open.eventually_mem h).mono fun _ hx => congrArg f (forget_ordered hx).symm
  exact ⟨(positionDerivative z h).trans L,
    (hL.comp z (ordered_hasDeriv h)).congr_of_eventuallyEq he⟩

theorem regular_coordinates (f : Chart → B) (x : Fin 39 → ℝ) :
    Regular f (unpack x) ↔ Regular (f ∘ unpack) x := by
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨coordinateEquiv.trans L,hL.comp x coordinateEquiv.hasFDerivAt⟩
  rintro ⟨L,hL⟩
  have he : f =ᶠ[𝓝 (unpack x)] (f ∘ unpack) ∘ pack :=
    Eventually.of_forall fun y => congrArg f (unpack_pack y).symm
  have hh : HasFDerivAt (f ∘ unpack) L.toContinuousLinearMap (pack (unpack x)) := by
    rwa [pack_unpack]
  exact ⟨coordinateEquiv.symm.trans L,
    (hh.comp (unpack x) coordinateEquiv.symm.hasFDerivAt).congr_of_eventuallyEq he⟩

end
end StructureCompetition.Marks45
