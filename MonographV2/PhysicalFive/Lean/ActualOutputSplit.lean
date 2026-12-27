import RankEqualDimension
import StructureCompetition.Physical45.PackedSlots
import Mathlib.Data.Fin.Tuple.Basic
namespace StructureCompetition.Physical45.CompensationRoots
open Marks45
noncomputable section
abbrev LowerOutput := Fin 30 → ℝ
abbrev UpperOutput := Fin 9 → ℝ
abbrev FullOutput := Fin 39 → ℝ
def lowerIndices : Fin 30 → Fin 39 := ![1,2,4,5,6,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30,32,33,34,35,36,37,38]
def upperIndices : Fin 9 → Fin 39 := ![0,3,7,11,15,19,23,27,31]
def outputIndex : Fin 30 ⊕ Fin 9 → Fin 39 := Sum.elim lowerIndices upperIndices
theorem outputIndex_bijective : Function.Bijective outputIndex := by decide
noncomputable def outputIndexEquiv : Fin 30 ⊕ Fin 9 ≃ Fin 39 := Equiv.ofBijective outputIndex outputIndex_bijective
/-- Exact decomposition of the original 39 output slots: the 9 retained
cubic coefficients t^0, ..., t^8 times U^3 and all other 30 rows. -/
def outputSplit : FullOutput ≃ₗ[ℝ] LowerOutput × UpperOutput where
 toFun y := (y ∘ lowerIndices,y ∘ upperIndices)
 invFun y i := Sum.elim y.1 y.2 (outputIndexEquiv.symm i)
 left_inv y := by
   funext i
   change Sum.elim (y ∘ lowerIndices) (y ∘ upperIndices) (outputIndexEquiv.symm i) = y i
   calc
     _ = y (outputIndexEquiv (outputIndexEquiv.symm i)) := by
       generalize outputIndexEquiv.symm i = a
       cases a <;> rfl
     _ = y i := congrArg y (outputIndexEquiv.apply_symm_apply i)
 right_inv y := by
   apply Prod.ext <;> funext i
   · change Sum.elim y.1 y.2 (outputIndexEquiv.symm (outputIndexEquiv (.inl i))) = y.1 i
     rw [Equiv.symm_apply_apply]; rfl
   · change Sum.elim y.1 y.2 (outputIndexEquiv.symm (outputIndexEquiv (.inr i))) = y.2 i
     rw [Equiv.symm_apply_apply]; rfl
 map_add' x y := rfl
 map_smul' r x := rfl

def outputSplitCLM : FullOutput ≃L[ℝ] LowerOutput × UpperOutput :=
 outputSplit.toContinuousLinearEquiv

theorem upper_slot (i : Fin 9) : Physical45.slot (upperIndices i) = 4*i.val+3 := by decide +revert
theorem lower_finrank : Module.finrank ℝ LowerOutput = 30 := by simp
theorem upper_finrank : Module.finrank ℝ UpperOutput = 9 := by simp
#print axioms outputIndex_bijective
#print axioms upper_slot
#print axioms outputSplit
end
end StructureCompetition.Physical45.CompensationRoots
