module

public import StructureCompetition.Marks45.OutputForms

/-!
# The active map and shape extend jointly as polynomial maps

NIL-PHYSICAL-44.md §1. The four table entries and all thirty-nine
program coordinates vary independently. This includes the zero table
and all signs of the position discriminant.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem model_polynomial (i : Fin 39) :
    ∃ p : Symbol, ∀ s z, model s z i = specialize s z p :=
  ⟨outputForm.coefficient (Physical45.slot i),fun _ _ => rfl⟩

theorem shape_polynomial (i : Fin 4) :
    ∃ p : Symbol, ∀ s z, shape s z i = specialize s z p :=
  ⟨lowerForm.coefficient (shapeSlot i),fun _ _ => rfl⟩

theorem model_smooth :
    ContDiff ℝ ω (fun x : TableEntries × Chart => model x.1 x.2) :=
  contDiff_pi.mpr (fun i => symbol_smooth (outputForm.coefficient (Physical45.slot i)))

theorem shape_smooth :
    ContDiff ℝ ω (fun x : TableEntries × Chart => shape x.1 x.2) :=
  contDiff_pi.mpr (fun i => symbol_smooth (lowerForm.coefficient (shapeSlot i)))

theorem table_smooth :
    ContDiff ℝ ω (fun x : ℝ × ℝ × ℝ × ℝ => physicalTable x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold physicalTable
  fun_prop

theorem compose_table {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TableEntries → Chart → E) (hf : ContDiff ℝ ω (fun x : TableEntries × Chart => f x.1 x.2))
    (a b c : ℝ) : ContDiff ℝ ω (fun x : ℝ × Chart => f (physicalTable a b c x.1) x.2) := by
  have ht : ContDiff ℝ ω (fun x : ℝ × Chart => (physicalTable a b c x.1,x.2)) := by
    unfold physicalTable
    fun_prop
  exact hf.comp ht

theorem model_path (a b c : ℝ) :
    ContDiff ℝ ω (fun x : ℝ × Chart => model (physicalTable a b c x.1) x.2) :=
  compose_table model model_smooth a b c

theorem shape_path (a b c : ℝ) :
    ContDiff ℝ ω (fun x : ℝ × Chart => shape (physicalTable a b c x.1) x.2) :=
  compose_table shape shape_smooth a b c

theorem model_regular (s : TableEntries) {z : Chart} (h : 0 < discriminant z) :
    Regular (model s) z ↔ Regular (model s ∘ forget) (ordered z) :=
  regular_change h _

end
end StructureCompetition.Marks45
