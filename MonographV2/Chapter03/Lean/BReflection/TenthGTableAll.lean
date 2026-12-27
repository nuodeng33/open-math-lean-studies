import BReflection.TenthGTable0
import BReflection.TenthGTable1
import BReflection.TenthGTable2
import BReflection.TenthGTable3
import BReflection.TenthGTable4
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem tenthg_table_all {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (e : Fin 5) (d : Fin 3) (c : Bool)
    (hc : TableCuts z e d c) (hz : ∀ j,evalTerms (chartTerms (tableMode e c) j) z=0) : TablePending e d c ∨ TableCorner z e d c := by
  fin_cases e
  · exact tenthg_table_0 z d c hc hz
  · exact tenthg_table_1 z d c hc hz
  · exact tenthg_table_2 z d c hc hz
  · exact tenthg_table_3 z d c hc hz
  · exact tenthg_table_4 z d c hc hz
#print axioms tenthg_table_all
end
end MultiplicationBudget.BReflection.TenthG

