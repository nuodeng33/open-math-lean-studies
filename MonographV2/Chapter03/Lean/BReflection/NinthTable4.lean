import BReflection.NinthConstantConsumers
import BReflection.NinthConsumeBatch01
import BReflection.NinthConsumeBatch04
import BReflection.NinthConsumeBatch06
import BReflection.NinthConsumeBatch07
import BReflection.NinthConsumeBatch09
import BReflection.NinthTableDef
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_4 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z 4 d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode 4 u c) j) z=0) : TablePending 4 d u c ∨ TableCorner z 4 d u c := by
  rcases hc with ⟨hodd,hpre,heven,hU,hC⟩
  fin_cases d <;> cases u <;> cases c

  · left; exact ⟨by decide,rfl,rfl,rfl⟩
  · exact False.elim (reject_a129 z (hC rfl) hodd (heven 3 rfl) hz)
  · exact False.elim (reject_a130 z hodd (heven 3 rfl) (hU rfl) hz)
  · exact False.elim (reject_a131 z (hC rfl) hodd (heven 3 rfl) (hU rfl) hz)
  · exact False.elim (reject_a126 z hodd (hpre 0 (by decide)) (heven 3 rfl) hz)
  · exact False.elim (reject_a127 z (hC rfl) hodd (hpre 0 (by decide)) (heven 3 rfl) hz)
  · exact False.elim (reject_c_tf10 z hodd (hpre 0 (by decide)) (heven 3 rfl) (hU rfl) hz)
  · exact False.elim (reject_c_tf11 z (hC rfl) hodd (hpre 0 (by decide)) (heven 3 rfl) (hU rfl) hz)
  · exact False.elim (reject_a132 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 3 rfl) hz)
  · exact False.elim (reject_c_ts01 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 3 rfl) hz)
  · exact False.elim (reject_a133 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 3 rfl) (hU rfl) hz)
  · exact False.elim (reject_c_ts11 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 3 rfl) (hU rfl) hz)
#print axioms ninth_table_4
end
end MultiplicationBudget.BReflection.Ninth

