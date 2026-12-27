module

public import StructureCompetition.PencilSelection.Low
public import Mathlib.Tactic.FinCases

/-!
# The thirty-nine interpolation coordinates

NIL-SECANT-44-CHECK.md §1. First the eleven shared input slots, then
the intercepts and slopes of all thirteen affine functions, then σ and π.
No discriminant or split hypothesis enters the coordinate space.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev Eleven := Fin 11 → ℝ
abbrev Thirteen := Fin 13 → ℝ
abbrev Chart := Eleven × Thirteen × Thirteen × ℝ × ℝ

def unpack (x : Fin 39 → ℝ) : Chart :=
  (fun i => x ⟨i.val,by omega⟩,
    fun i => x ⟨11+i.val,by omega⟩,
    fun i => x ⟨24+i.val,by omega⟩,x 37,x 38)

def pack (z : Chart) : Fin 39 → ℝ :=
  ![z.1 0,z.1 1,z.1 2,z.1 3,z.1 4,z.1 5,z.1 6,
    z.1 7,z.1 8,z.1 9,z.1 10,z.2.1 0,z.2.1 1,z.2.1 2,
    z.2.1 3,z.2.1 4,z.2.1 5,z.2.1 6,z.2.1 7,z.2.1 8,z.2.1 9,
    z.2.1 10,z.2.1 11,z.2.1 12,z.2.2.1 0,z.2.2.1 1,z.2.2.1 2,z.2.2.1 3,
    z.2.2.1 4,z.2.2.1 5,z.2.2.1 6,z.2.2.1 7,z.2.2.1 8,z.2.2.1 9,z.2.2.1 10,
    z.2.2.1 11,z.2.2.1 12,z.2.2.2.1,z.2.2.2.2]

theorem pack_unpack (x : Fin 39 → ℝ) : pack (unpack x) = x := by
  funext i
  fin_cases i <;> rfl

theorem unpack_pack (z : Chart) : unpack (pack z) = z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  all_goals funext i; fin_cases i <;> rfl

def coordinates : (Fin 39 → ℝ) ≃ₗ[ℝ] Chart where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_dimension : finrank ℝ Chart = 39 := by
  rw [← coordinates.finrank_eq,finrank_pi]
  simp

end
end StructureCompetition.Marks45
