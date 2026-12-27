import BReflection.TenthGConstantConsumers
import BReflection.TenthGConsumeBatch06
import BReflection.TenthGConsumeBatch08
import BReflection.TenthGConsumeBatch13
import BReflection.TenthGTableDef
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem tenthg_table_0 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (c : Bool)
    (hc : TableCuts z 0 d c) (hz : ∀ j,evalTerms (chartTerms (tableMode 0 c) j) z=0) : TablePending 0 d c ∨ TableCorner z 0 d c := by
  rcases hc with ⟨hodd,hpre,heven,hC,h6,h9⟩
  fin_cases d <;> cases c

  · left; exact ⟨rfl,rfl,rfl⟩
  · exact False.elim (reject_a152 z hodd (hC rfl) h6 h9 hz)
  · exact False.elim (reject_a168 z (hpre 0 (by decide)) hodd h6 h9 hz)
  · exact False.elim (reject_a169 z (hpre 0 (by decide)) (hC rfl) hodd h6 h9 hz)
  · exact False.elim (reject_a165 z (hpre 0 (by decide)) (hpre 1 (by decide)) hodd h6 h9 hz)
  · exact False.elim (reject_c_g401 z (hpre 0 (by decide)) (hC rfl) (hpre 1 (by decide)) hodd h6 h9 hz)
#print axioms tenthg_table_0
end
end MultiplicationBudget.BReflection.TenthG

