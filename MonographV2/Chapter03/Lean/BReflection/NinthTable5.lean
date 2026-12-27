import BReflection.NinthConstantConsumers
import BReflection.NinthConsumeBatch14
import BReflection.NinthCornerPins
import BReflection.NinthTableDef
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_5 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z 5 d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode 5 u c) j) z=0) : TablePending 5 d u c ∨ TableCorner z 5 d u c := by
  rcases hc with ⟨hodd,hpre,heven,hU,hC⟩
  fin_cases d <;> cases u <;> cases c

  · left; exact ⟨by decide,rfl,rfl,rfl⟩
  · exact False.elim (reject_c_rh01 z (hC rfl) hodd (heven 4 rfl) hz)
  · exact False.elim (reject_a123 z hodd (heven 4 rfl) (hU rfl) hz)
  · exact False.elim (reject_c_rh11 z (hC rfl) hodd (heven 4 rfl) (hU rfl) hz)
  · right
    left
    exact ⟨rfl,rfl,rfl,rfl,fun i h₁ h₂=>pin_rf00 z hodd (hpre 0 (by decide)) (heven 4 rfl) hz i h₁ h₂⟩
  · exact False.elim (reject_c_rf01 z (hC rfl) hodd (hpre 0 (by decide)) (heven 4 rfl) hz)
  · exact False.elim (reject_c_rf10 z hodd (hpre 0 (by decide)) (heven 4 rfl) (hU rfl) hz)
  · exact False.elim (reject_c_rf11 z (hC rfl) hodd (hpre 0 (by decide)) (heven 4 rfl) (hU rfl) hz)
  · exact False.elim (reject_c_rs00 z (hpre 1 (by decide)) (hpre 0 (by decide)) (heven 4 rfl) hodd hz)
  · exact False.elim (reject_c_rs01 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) (heven 4 rfl) hodd hz)
  · exact False.elim (reject_c_rs10 z (hpre 1 (by decide)) (hpre 0 (by decide)) (heven 4 rfl) hodd (hU rfl) hz)
  · exact False.elim (reject_c_rs11 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) (heven 4 rfl) hodd (hU rfl) hz)
#print axioms ninth_table_5
end
end MultiplicationBudget.BReflection.Ninth

