import BReflection.NinthConstantConsumers
import BReflection.NinthConsumeBatch01
import BReflection.NinthConsumeBatch02
import BReflection.NinthConsumeBatch10
import BReflection.NinthCornerPins
import BReflection.NinthTableDef
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_2 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z 2 d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode 2 u c) j) z=0) : TablePending 2 d u c ∨ TableCorner z 2 d u c := by
  rcases hc with ⟨hodd,hpre,heven,hU,hC⟩
  fin_cases d <;> cases u <;> cases c

  · left; exact ⟨by decide,rfl,rfl,rfl⟩
  · exact False.elim (reject_c_xh01 z (hC rfl) hodd (heven 1 rfl) hz)
  · exact False.elim (reject_a145 z hodd (hU rfl) (heven 1 rfl) hz)
  · exact False.elim (reject_c_xh11 z (hC rfl) hodd (hU rfl) (heven 1 rfl) hz)
  · exact False.elim (reject_a142 z hodd (hpre 0 (by decide)) (heven 1 rfl) hz)
  · exact False.elim (reject_a143 z (hC rfl) hodd (hpre 0 (by decide)) (heven 1 rfl) hz)
  · exact False.elim (reject_c_xf10 z hodd (hpre 0 (by decide)) (hU rfl) (heven 1 rfl) hz)
  · exact False.elim (reject_c_xf11 z (hC rfl) hodd (hpre 0 (by decide)) (hU rfl) (heven 1 rfl) hz)
  · exact False.elim (reject_c_xs00 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 1 rfl) hz)
  · exact False.elim (reject_c_xs01 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 1 rfl) hz)
  · right
    right; left
    exact ⟨rfl,rfl,rfl,rfl,fun i h₁ h₂=>pin_xs10 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) (heven 1 rfl) hz i h₁ h₂⟩
  · exact False.elim (reject_c_xs11 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) (heven 1 rfl) hz)
#print axioms ninth_table_2
end
end MultiplicationBudget.BReflection.Ninth

