module

public import StructureCompetition.Marks45.SmoothMap
public import StructureCompetition.Marks45.ActualForms
public import StructureCompetition.Marks45.AllRows

/-!
# Physical agreement of the active model and the counted shape

NIL-PHYSICAL-44.md §1. Division by a power of τ is needed only for
the active coordinate extraction. Each of the four pure shape rows
has the same value directly in the ordinary basis at every scale.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable (a b c : ℝ) {τ : ℝ}

theorem output_entry (τ : ℝ) (z : Chart) (k : ℕ) :
    Physical45.entry a b c k (output (Physical45.quartic a b c) (C τ*X) z) =
      τ^(k%4)*outputForm.slot k (physicalTable a b c τ) z := by
  have he := formula_entry a b c τ k z outputForm output_limit.le
  rw [outputForm_eq] at he
  exact he

theorem lower_entry (τ : ℝ) (z : Chart) (k : ℕ) :
    Physical45.entry a b c k (G (Physical45.quartic a b c) (C τ*X) z) =
      τ^(k%4)*lowerForm.slot k (physicalTable a b c τ) z := by
  have he := formula_entry a b c τ k z lowerForm (lower_limit.trans_le (by decide))
  rw [lowerForm_eq] at he
  exact he

theorem model_physical (hτ : τ ≠ 0) (z : Chart) :
    model (physicalTable a b c τ) z =
      Physical45.active a b c τ (output (Physical45.quartic a b c) (C τ*X) z) := by
  have he := formula_active a b c τ z hτ outputForm output_limit.le
  rw [outputForm_eq] at he
  exact he

theorem shape_pure (i : Fin 4) : shapeSlot i % 4 = 0 := by
  fin_cases i <;> rfl

theorem shape_physical (τ : ℝ) (z : Chart) (i : Fin 4) :
    shape (physicalTable a b c τ) z i =
      Physical45.entry a b c (shapeSlot i) (G (Physical45.quartic a b c) (C τ*X) z) := by
  rw [lower_entry,shape_pure,pow_zero,one_mul]
  rfl

theorem physical_regular (hτ : τ ≠ 0) {z : Chart} (h : 0 < discriminant z) :
    Regular (model (physicalTable a b c τ)) z ↔
      Regular (fun d : Ordered => Physical45.active a b c τ
        (output (Physical45.quartic a b c) (C τ*X) (forget d))) (ordered z) := by
  rw [regular_change h]
  have he : model (physicalTable a b c τ) ∘ forget =
      (fun d : Ordered => Physical45.active a b c τ
        (output (Physical45.quartic a b c) (C τ*X) (forget d))) :=
    funext fun d => model_physical a b c hτ (forget d)
  rw [he]

end
end StructureCompetition.Marks45
