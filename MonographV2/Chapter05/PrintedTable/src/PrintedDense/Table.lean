import PrintedDense.RealDirections
import PrintedDense.R0.Final
import PrintedDense.R1.Final
import PrintedDense.R2.Final
import PrintedDense.R3.Final
import PrintedDense.R4.Final
import PrintedDense.R5.Final
import PrintedDense.R6.Final
import PrintedDense.R7.Final

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedDense
open PrintedSource
noncomputable section

theorem jacobian_residues (i : Fin 8) :
    (printedJacobian i).det = (printedJacDet i : ZMod 1009) := by
  fin_cases i
  · exact R0.printed_det
  · exact R1.printed_det
  · exact R2.printed_det
  · exact R3.printed_det
  · exact R4.printed_det
  · exact R5.printed_det
  · exact R6.printed_det
  · exact R7.printed_det

/-- All displayed residue pairs at the seed 1234 centers, together with
nonvanishing of the corresponding matrices over the real numbers. -/
theorem tables (i : Fin 8) :
    (firstMap (ZMod 1009) i).det = (printedDet i : ZMod 1009) ∧
    (secondMap (ZMod 1009) i).det = (printedJacDet i : ZMod 1009) ∧
    (firstMap ℝ i).det ≠ 0 ∧ (secondMap ℝ i).det ≠ 0 :=
  ⟨printed_source_determinants i,jacobian_residues i,
    regular_of_checked i (jacobian_residues i)⟩

theorem original_layouts (i : Fin 8) : ValidLayout i := by
  fin_cases i
  · exact valid_layout R0.correct_size R0.valid_heads
  · exact valid_layout R1.correct_size R1.valid_heads
  · exact valid_layout R2.correct_size R2.valid_heads
  · exact valid_layout R3.correct_size R3.valid_heads
  · exact valid_layout R4.correct_size R4.valid_heads
  · exact valid_layout R5.correct_size R5.valid_heads
  · exact valid_layout R6.correct_size R6.valid_heads
  · exact valid_layout R7.correct_size R7.valid_heads

/-- Simultaneous choice of the original variations for every requested
output block, with no parameter available outside the table. -/
theorem original_maps_onto (i : Fin 8) : Onto i :=
  onto_of_checked (original_layouts i) (jacobian_residues i)

#print axioms original_maps_onto
#print axioms jacobian_residues
#print axioms tables
end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedDense
