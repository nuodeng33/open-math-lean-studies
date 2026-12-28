module

public import ActualWeakBridge
public import PertColumnBase
public import StructureCompetition.SevenMarks.ExampleData
public import StructureCompetition.SevenMarks.Sharp

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Polynomial
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped Polynomial
noncomputable section
set_option linter.unusedSimpArgs true
def baseR : Raw := fun i => (baseQ i : ℝ)

theorem actual_base_prefix : rawPrefix baseR = Example.basePrefix := by
  norm_num [rawPrefix,baseR,baseQ,List.getD,Example.basePrefix]

theorem actual_base_P : rawUpperArm baseR = Example.crossF := by
  norm_num [rawUpperArm,baseR,baseQ,List.getD,Example.crossF]

theorem actual_base_W : rawLowerArm baseR = Example.crossG := by
  norm_num [rawLowerArm,baseR,baseQ,List.getD,Example.crossG]

set_option maxHeartbeats 1000000 in
theorem actual_base_M : rawUpperRows baseR =
    fromSquare Example.basePrefix Example.crossF (Example.fixed true) := by
  norm_num [rawUpperRows,baseR,baseQ,List.getD,fromSquare,sqRows,polar,Rows.combine,
    Example.basePrefix,Prefix.u,Prefix.v,Prefix.h,Example.crossF,Example.fixed,
    Example.C₀,Example.change,Example.p,Example.A,Example.E₀]

set_option maxHeartbeats 1000000 in
theorem actual_base_N : rawLowerRows baseR =
    (productRows Example.basePrefix Example.crossF Example.crossG).combine (Example.linear true) (1/2) (-1/4) := by
  norm_num [rawLowerRows,baseR,baseQ,List.getD,productRows,polar,Rows.combine,
    Example.basePrefix,Prefix.u,Prefix.v,Prefix.h,Example.crossF,Example.crossG,
    Example.linear,Example.shift,Example.change]

theorem oldPart_association (a b c d e f : ℝ) :
    rawOld Example.basePrefix a b c d e f = Example.oldPart a b c d e f := by
  unfold rawOld Example.oldPart
  ring

set_option maxHeartbeats 1000000 in
theorem actual_base : rawData baseR = Example.sample true := by
  unfold rawData Example.sample
  rw [actual_base_prefix,actual_base_P,actual_base_M,actual_base_N]
  norm_num [baseR,baseQ,List.getD,oldPart_association]

#print axioms actual_base_M
#print axioms actual_base_N
#print axioms actual_base
end
end Chapter10.WeakJacobian.Paper.Pert
