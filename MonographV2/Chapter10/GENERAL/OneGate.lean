import SheetTransfer
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section
set_option maxRecDepth 4096

lemma oneGate_coeff0 (z : RawWeights 1) :
    rawMap 1 z 0 = (show Fin 9 → ℝ from z) 6 + (show Fin 9 → ℝ from z) 8 * ((show Fin 9 → ℝ from z) 0*(show Fin 9 → ℝ from z) 3) := by
  change Fin 9 → ℝ at z
  simp [rawMap,rawPoly,readout,line,wire,weights,row,slots,width,Finset.sum_range_succ,coeff_mul]

lemma oneGate_coeff1 (z : RawWeights 1) :
    rawMap 1 z 1 = (show Fin 9 → ℝ from z) 7 + (show Fin 9 → ℝ from z) 8 * ((show Fin 9 → ℝ from z) 0*(show Fin 9 → ℝ from z) 4+(show Fin 9 → ℝ from z) 1*(show Fin 9 → ℝ from z) 3) := by
  change Fin 9 → ℝ at z
  simp [rawMap,rawPoly,readout,line,wire,weights,row,slots,width,Finset.sum_range_succ,coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ,coeff_X]

lemma oneGate_coeff2 (z : RawWeights 1) :
    rawMap 1 z 2 = (show Fin 9 → ℝ from z) 8 * ((show Fin 9 → ℝ from z) 1*(show Fin 9 → ℝ from z) 4) := by
  change Fin 9 → ℝ at z
  simp [rawMap,rawPoly,readout,line,wire,weights,row,slots,width,Finset.sum_range_succ,coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ,coeff_X]

end
end MF01.General
