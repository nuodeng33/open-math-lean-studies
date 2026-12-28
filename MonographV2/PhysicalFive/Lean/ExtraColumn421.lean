module
public import Blocks421Data
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases

/-! The extra coordinate of the symmetric pair and the fifth cubic column. -/
@[expose] public section
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace

set_option maxHeartbeats 4800000
set_option maxRecDepth 15000

def extendedSlots421 : Fin 5 → Fin 39 := ![0, 3, 7, 11, 15]

def extendedRows421 : Matrix (Fin 5) (Fin 5) (ZMod 421) :=
  Matrix.of ![![140, 400, 16, 359, 294], ![353, 189, 264, 65, 416],
    ![332, 173, 328, 38, 117], ![309, 137, 98, 152, 379], ![5, 251, 47, 236, 73]]

theorem extended_entries421 (s : Fin 3) :
    (∀ j, C s 3 38 (extendedSlots421 j) = extendedRows421 0 j) ∧
    (∀ h : Fin 3, ∀ j, C s ⟨4+h.val, by omega⟩ 37 (extendedSlots421 j) =
      extendedRows421 h.succ.castSucc j) ∧
    ∀ j, C s 3 37 (extendedSlots421 j) = extendedRows421 4 j := by
  fin_cases s <;> decide +kernel

theorem extended_det421 : extendedRows421.det = 178 := by
  simp only [Matrix.det_succ_row_zero, Matrix.det_fin_zero]
  decide +kernel

def extendOrder421 (f : Fin 3 → Fin 3) : Fin 5 → Fin 5 :=
  ![0, (f 0).succ.castSucc, (f 1).succ.castSucc, (f 2).succ.castSucc, 4]

theorem extendOrder_injective (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    Function.Injective (extendOrder421 f) := by
  have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      Function.Injective (![0, a.succ.castSucc, b.succ.castSucc, c.succ.castSucc, 4] :
          Fin 5 → Fin 5) := by decide +kernel
  exact h (f 0) (f 1) (f 2) (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))

theorem extended_permute421 (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    (extendedRows421.submatrix (extendOrder421 f) id).det ≠ 0 := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (extendOrder_injective f hf))
  change (extendedRows421.submatrix e id).det ≠ 0
  rw [Matrix.det_permute, extended_det421]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> rw [h] <;> decide +kernel

#print axioms extended_entries421
#print axioms extended_det421
#print axioms extendOrder_injective
#print axioms extended_permute421
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
