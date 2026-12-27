module

public import StructureCompetition.PencilSelection.PolarInverse
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# The exact-target penalty on the ordinary coefficient sphere

PAIR-OBSTRUCTION.md §6, equation (9). The target space is the
degree-at-most-forty-four coefficient subspace with its inherited
Euclidean norm and the surface measure from its own volume.
Including one as a cost implements the cap even for an empty
set of exact weak decompositions.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

abbrev Target44 := ↥(image (belowRow 44))
abbrev Directions44 := ↥(Metric.sphere (0 : Target44) 1)

def angleMeasure : Measure Directions44 := (volume : Measure Target44).toSphere

def asVector (v : Directions44) : Ambient := v.val.val

def exactPenalties (R : RawPencil → Prop) (v : Ambient) : Set ℝ :=
  insert 1 {c | ∃ Q : RawPencil, R Q ∧ ∃ z ∈ Q.old,
    coefficients (Q.f*Q.g+z) = v ∧ pairPenalty Q z = c}

def fixedPrice (R : RawPencil → Prop) (v : Directions44) :=
  sInf (exactPenalties R (asVector v))

def worstPrice (R : RawPencil → Prop) := essSup (fixedPrice R) angleMeasure

def fullCost (v : Ambient) := Metric.infDist v (closure allSevenImage)
def fullError := sSup (Set.range (fun v : Directions44 => fullCost (asVector v)))
def chartError := sSup (Set.range (fun v : Directions44 => markedCost (asVector v)))

theorem target_nontrivial : Nontrivial Target44 := by
  have hm : (1 : ℝ[X]) ∈ belowRow 44 := below_iff.mpr (by simp)
  refine ⟨0,⟨_,Submodule.mem_map_of_mem hm⟩,?_⟩
  intro he
  have h := congrArg (fun x : Target44 => x.val (0 : Fin 65)) he
  change (0:ℝ) = (1:ℝ[X]).coeff 0 at h
  simp at h

theorem angle_nonzero : angleMeasure ≠ 0 := by
  let := target_nontrivial
  exact Measure.toSphere_ne_zero _

theorem directions_nonempty : Nonempty Directions44 := by
  let := target_nontrivial
  exact (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

theorem vector_norm (v : Directions44) : ‖asVector v‖ = 1 := by
  have h := Metric.mem_sphere.mp v.property
  rw [dist_zero_right] at h
  exact h

theorem vector_continuous : Continuous asVector :=
  continuous_subtypeVal.comp continuous_subtypeVal

theorem markedCost_norm (v : Ambient) : markedCost v ≤ ‖v‖ := by
  rw [markedCost,← ordinary_marked_equal,Metric.infDist_closure]
  exact ordinary_dist_zero v

theorem full_le_marked (v : Ambient) : fullCost v ≤ markedCost v :=
  Metric.infDist_le_infDist_of_subset (closure_mono marked_actual)
    (marked_nonempty.mono subset_closure)

variable (R : RawPencil → Prop)

theorem fixed_lower (v : Directions44) : markedCost (asVector v) ≤ fixedPrice R v := by
  refine le_csInf (show (exactPenalties R (asVector v)).Nonempty from
    ⟨1,Set.mem_insert _ _⟩) ?_
  rintro c (rfl|⟨Q,_,z,hz,he,rfl⟩)
  · exact (markedCost_norm _).trans_eq (vector_norm _)
  rw [← he]
  exact Q.marked_comparison hz

theorem fixed_bdd (v : Ambient) : BddBelow (exactPenalties R v) := by
  refine ⟨0,?_⟩
  rintro _ (rfl|⟨Q,_,z,hz,_,rfl⟩)
  · exact zero_le_one
  exact Metric.infDist_nonneg.trans (Q.marked_comparison hz)

theorem fixed_upper (v : Directions44) : fixedPrice R v ≤ 1 :=
  csInf_le (fixed_bdd R _) (Set.mem_insert ..)

theorem fixed_nonneg (v : Directions44) : 0 ≤ fixedPrice R v :=
  Metric.infDist_nonneg.trans (fixed_lower R v)

end
end StructureCompetition.PencilSelection
