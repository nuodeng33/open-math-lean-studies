import SegmentTransfer.PrintedRow0
import SegmentTransfer.PrintedRow1
import SegmentTransfer.PrintedRow2
import SegmentTransfer.PrintedRow3
import SegmentTransfer.PrintedRow4
import SegmentTransfer.PrintedRow5
import SegmentTransfer.PrintedRow6
import SegmentTransfer.PrintedRow7

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedSource

/-- The small source determinants printed in §5.11, with the original
pseudo-random stream restarted at seed 1234 in each row. -/
theorem printed_source_determinants (i : Fin 8) :
    (sourceMatrix (printed i)).det = (printedDet i : ZMod 1009) := by
  fin_cases i
  · exact source_det_0
  · exact source_det_1
  · exact source_det_2
  · exact source_det_3
  · exact source_det_4
  · exact source_det_5
  · exact source_det_6
  · exact source_det_7

#print axioms printed_source_determinants

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedSource
