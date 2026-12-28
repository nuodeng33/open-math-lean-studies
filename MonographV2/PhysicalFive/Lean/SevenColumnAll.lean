import SevenColumn00
import SevenColumn01
import SevenColumn02
import SevenColumn03
import SevenColumn04
import SevenColumn05
import SevenColumn06
import SevenColumn10
import SevenColumn11
import SevenColumn12
import SevenColumn13
import SevenColumn14
import SevenColumn15
import SevenColumn16
import SevenColumn20
import SevenColumn21
import SevenColumn22
import SevenColumn23
import SevenColumn24
import SevenColumn25
import SevenColumn26
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section

theorem all_local_rows (i : Fin 3) (j : Fin 7) : LocalRow i j := by
  fin_cases i <;> fin_cases j
  · exact Block.point00
  · exact Block.point01
  · exact Block.point02
  · exact Block.point03
  · exact Block.point04
  · exact Block.point05
  · exact Block.point06
  · exact Block.point10
  · exact Block.point11
  · exact Block.point12
  · exact Block.point13
  · exact Block.point14
  · exact Block.point15
  · exact Block.point16
  · exact Block.point20
  · exact Block.point21
  · exact Block.point22
  · exact Block.point23
  · exact Block.point24
  · exact Block.point25
  · exact Block.point26

#print axioms all_local_rows
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
