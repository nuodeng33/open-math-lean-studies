import BReflection.TenthGConstantConsumers
import BReflection.TenthGConsumeBatch01
import BReflection.TenthGConsumeBatch02
import BReflection.TenthGConsumeBatch07
import BReflection.TenthGConsumeBatch09
import BReflection.TenthGConsumeBatch12
import BReflection.TenthGTableDef
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem tenthg_table_1 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (c : Bool)
    (hc : TableCuts z 1 d c) (hz : ∀ j,evalTerms (chartTerms (tableMode 1 c) j) z=0) : TablePending 1 d c ∨ TableCorner z 1 d c := by
  rcases hc with ⟨hodd,hpre,heven,hC,h6,h9⟩
  fin_cases d <;> cases c

  · exact False.elim (reject_a153 z hodd (heven 0 rfl) h6 h9 hz)
  · exact False.elim (reject_a154 z hodd (hC rfl) (heven 0 rfl) h6 h9 hz)
  · exact False.elim (reject_a170 z (hpre 0 (by decide)) (heven 0 rfl) hodd h6 h9 hz)
  · exact False.elim (reject_a171 z (hpre 0 (by decide)) (hC rfl) (heven 0 rfl) hodd h6 h9 hz)
  · exact False.elim (reject_a166 z (hpre 0 (by decide)) (heven 0 rfl) (hpre 1 (by decide)) hodd h6 h9 hz)
  · exact False.elim (reject_c_g411 z (hpre 0 (by decide)) (hC rfl) (heven 0 rfl) (hpre 1 (by decide)) hodd h6 h9 hz)
#print axioms tenthg_table_1
end
end MultiplicationBudget.BReflection.TenthG

