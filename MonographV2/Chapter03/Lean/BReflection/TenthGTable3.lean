import BReflection.TenthGConstantConsumers
import BReflection.TenthGConsumeBatch01
import BReflection.TenthGCornerPins
import BReflection.TenthGTableDef
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem tenthg_table_3 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (c : Bool)
    (hc : TableCuts z 3 d c) (hz : ∀ j,evalTerms (chartTerms (tableMode 3 c) j) z=0) : TablePending 3 d c ∨ TableCorner z 3 d c := by
  rcases hc with ⟨hodd,hpre,heven,hC,h6,h9⟩
  fin_cases d <;> cases c

  · right; exact ⟨rfl,rfl,rfl,pin_g030 z hodd (heven 2 rfl) h6 h9 hz⟩
  · exact False.elim (reject_c_g031 z hodd (hC rfl) (heven 2 rfl) h6 h9 hz)
  · exact False.elim (reject_a174 z (hpre 0 (by decide)) hodd (heven 2 rfl) h6 h9 hz)
  · exact False.elim (reject_c_g731 z (hpre 0 (by decide)) (hC rfl) hodd (heven 2 rfl) h6 h9 hz)
  · exact False.elim (reject_c_g430 z (hpre 0 (by decide)) (hpre 1 (by decide)) (heven 2 rfl) hodd h6 h9 hz)
  · exact False.elim (reject_c_g431 z (hpre 0 (by decide)) (hC rfl) (hpre 1 (by decide)) (heven 2 rfl) hodd h6 h9 hz)
#print axioms tenthg_table_3
end
end MultiplicationBudget.BReflection.TenthG

