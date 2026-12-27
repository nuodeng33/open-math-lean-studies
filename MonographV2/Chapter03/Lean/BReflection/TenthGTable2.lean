import BReflection.TenthGConstantConsumers
import BReflection.TenthGConsumeBatch03
import BReflection.TenthGConsumeBatch08
import BReflection.TenthGConsumeBatch13
import BReflection.TenthGConsumeSys155
import BReflection.TenthGTableDef
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem tenthg_table_2 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (c : Bool)
    (hc : TableCuts z 2 d c) (hz : ∀ j,evalTerms (chartTerms (tableMode 2 c) j) z=0) : TablePending 2 d c ∨ TableCorner z 2 d c := by
  rcases hc with ⟨hodd,hpre,heven,hC,h6,h9⟩
  fin_cases d <;> cases c

  · exact False.elim (reject_a155 z hodd h6 (heven 1 rfl) h9 hz)
  · exact False.elim (reject_a156 z hodd (hC rfl) h6 (heven 1 rfl) h9 hz)
  · exact False.elim (reject_a172 z (hpre 0 (by decide)) hodd h6 (heven 1 rfl) h9 hz)
  · exact False.elim (reject_a173 z (hpre 0 (by decide)) (hC rfl) hodd h6 (heven 1 rfl) h9 hz)
  · exact False.elim (reject_c_g420 z (hpre 0 (by decide)) (hpre 1 (by decide)) hodd h6 (heven 1 rfl) h9 hz)
  · exact False.elim (reject_c_g421 z (hpre 0 (by decide)) (hC rfl) (hpre 1 (by decide)) hodd h6 (heven 1 rfl) h9 hz)
#print axioms tenthg_table_2
end
end MultiplicationBudget.BReflection.TenthG

