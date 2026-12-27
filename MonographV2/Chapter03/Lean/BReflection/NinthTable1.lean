import BReflection.NinthConstantConsumers
import BReflection.NinthConsumeBatch05
import BReflection.NinthConsumeBatch06
import BReflection.NinthConsumeBatch12
import BReflection.NinthConsumeBatch13
import BReflection.NinthConsumeBatch14
import BReflection.NinthTableDef
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_1 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z 1 d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode 1 u c) j) z=0) : TablePending 1 d u c ∨ TableCorner z 1 d u c := by
  rcases hc with ⟨hodd,hpre,heven,hU,hC⟩
  fin_cases d <;> cases u <;> cases c

  · left; exact ⟨by decide,rfl,rfl,rfl⟩
  · exact False.elim (reject_a104 z (hC rfl) (heven 0 rfl) hodd hz)
  · exact False.elim (reject_a105 z (heven 0 rfl) hodd (hU rfl) hz)
  · exact False.elim (reject_a106 z (hC rfl) (heven 0 rfl) hodd (hU rfl) hz)
  · exact False.elim (reject_a101 z (heven 0 rfl) hodd (hpre 0 (by decide)) hz)
  · exact False.elim (reject_a102 z (hC rfl) (heven 0 rfl) hodd (hpre 0 (by decide)) hz)
  · exact False.elim (reject_c_df10 z (heven 0 rfl) hodd (hpre 0 (by decide)) (hU rfl) hz)
  · exact False.elim (reject_c_df11 z (hC rfl) (heven 0 rfl) hodd (hpre 0 (by decide)) (hU rfl) hz)
  · exact False.elim (reject_a107 z (heven 0 rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd hz)
  · exact False.elim (reject_c_ds01 z (hC rfl) (heven 0 rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd hz)
  · exact False.elim (reject_a108 z (heven 0 rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) hz)
  · exact False.elim (reject_c_ds11 z (hC rfl) (heven 0 rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) hz)
#print axioms ninth_table_1
end
end MultiplicationBudget.BReflection.Ninth

