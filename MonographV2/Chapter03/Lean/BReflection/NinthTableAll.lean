import BReflection.NinthTable0
import BReflection.NinthTable1
import BReflection.NinthTable2
import BReflection.NinthTable3
import BReflection.NinthTable4
import BReflection.NinthTable5
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_all {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (e : Fin 6) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z e d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode e u c) j) z=0) : TablePending e d u c ∨ TableCorner z e d u c := by
  fin_cases e
  · exact ninth_table_0 z d u c hc hz
  · exact ninth_table_1 z d u c hc hz
  · exact ninth_table_2 z d u c hc hz
  · exact ninth_table_3 z d u c hc hz
  · exact ninth_table_4 z d u c hc hz
  · exact ninth_table_5 z d u c hc hz
#print axioms ninth_table_all
end
end MultiplicationBudget.BReflection.Ninth

