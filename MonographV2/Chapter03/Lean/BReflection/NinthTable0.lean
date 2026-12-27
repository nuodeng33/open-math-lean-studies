import BReflection.NinthConstantConsumers
import BReflection.NinthConsumeBatch03
import BReflection.NinthConsumeBatch06
import BReflection.NinthConsumeBatch10
import BReflection.NinthConsumeBatch12
import BReflection.NinthConsumeBatch13
import BReflection.NinthConsumeSys109
import BReflection.NinthTableDef
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_0 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z 0 d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode 0 u c) j) z=0) : TablePending 0 d u c ∨ TableCorner z 0 d u c := by
  rcases hc with ⟨hodd,hpre,heven,hU,hC⟩
  fin_cases d <;> cases u <;> cases c

  · left; exact ⟨by decide,rfl,rfl,rfl⟩
  · exact False.elim (reject_a112 z (hC rfl) hodd hz)
  · exact False.elim (reject_a113 z hodd (hU rfl) hz)
  · exact False.elim (reject_a114 z (hC rfl) hodd (hU rfl) hz)
  · exact False.elim (reject_a109 z hodd (hpre 0 (by decide)) hz)
  · exact False.elim (reject_a110 z (hC rfl) hodd (hpre 0 (by decide)) hz)
  · exact False.elim (reject_c_f10 z hodd (hpre 0 (by decide)) (hU rfl) hz)
  · exact False.elim (reject_c_f11 z (hC rfl) hodd (hpre 0 (by decide)) (hU rfl) hz)
  · exact False.elim (reject_a124 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd hz)
  · exact False.elim (reject_c_s01 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd hz)
  · exact False.elim (reject_a125 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) hz)
  · exact False.elim (reject_c_s11 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) hz)
#print axioms ninth_table_0
end
end MultiplicationBudget.BReflection.Ninth

