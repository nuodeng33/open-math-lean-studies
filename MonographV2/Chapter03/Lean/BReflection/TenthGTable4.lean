import BReflection.TenthGConstantConsumers
import BReflection.TenthGConsumeBatch01
import BReflection.TenthGConsumeBatch02
import BReflection.TenthGConsumeBatch09
import BReflection.TenthGConsumeBatch11
import BReflection.TenthGTableDef
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem tenthg_table_4 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (c : Bool)
    (hc : TableCuts z 4 d c) (hz : ∀ j,evalTerms (chartTerms (tableMode 4 c) j) z=0) : TablePending 4 d c ∨ TableCorner z 4 d c := by
  rcases hc with ⟨hodd,hpre,heven,hC,h6,h9⟩
  fin_cases d <;> cases c

  · exact False.elim (reject_a163 z hodd (heven 3 rfl) h6 h9 hz)
  · exact False.elim (reject_a164 z hodd (hC rfl) (heven 3 rfl) h6 h9 hz)
  · exact False.elim (reject_a175 z (hpre 0 (by decide)) hodd (heven 3 rfl) h6 h9 hz)
  · exact False.elim (reject_a176 z (hpre 0 (by decide)) (hC rfl) hodd (heven 3 rfl) h6 h9 hz)
  · exact False.elim (reject_a167 z (hpre 0 (by decide)) (hpre 1 (by decide)) hodd (heven 3 rfl) h6 h9 hz)
  · exact False.elim (reject_c_g451 z (hpre 0 (by decide)) (hC rfl) (hpre 1 (by decide)) hodd (heven 3 rfl) h6 h9 hz)
#print axioms tenthg_table_4
end
end MultiplicationBudget.BReflection.TenthG

