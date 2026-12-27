import BReflection.NinthConstantConsumers
import BReflection.NinthConsumeBatch09
import BReflection.NinthCornerPins
import BReflection.NinthTableDef
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

theorem ninth_table_3 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (d : Fin 3) (u c : Bool)
    (hc : TableCuts z 3 d u c) (hz : ∀ j,evalTerms (chartTerms (tableMode 3 u c) j) z=0) : TablePending 3 d u c ∨ TableCorner z 3 d u c := by
  rcases hc with ⟨hodd,hpre,heven,hU,hC⟩
  fin_cases d <;> cases u <;> cases c

  · left; exact ⟨by decide,rfl,rfl,rfl⟩
  · exact False.elim (reject_a135 z (hC rfl) hodd (heven 2 rfl) hz)
  · exact False.elim (reject_c_vh10 z hodd (hU rfl) (heven 2 rfl) hz)
  · exact False.elim (reject_c_vh11 z (hC rfl) hodd (hU rfl) (heven 2 rfl) hz)
  · exact False.elim (reject_c_vf00 z hodd (hpre 0 (by decide)) (heven 2 rfl) hz)
  · exact False.elim (reject_c_vf01 z (hC rfl) hodd (hpre 0 (by decide)) (heven 2 rfl) hz)
  · exact False.elim (reject_c_vf10 z hodd (hpre 0 (by decide)) (hU rfl) (heven 2 rfl) hz)
  · exact False.elim (reject_c_vf11 z (hC rfl) hodd (hpre 0 (by decide)) (hU rfl) (heven 2 rfl) hz)
  · right
    right; right
    exact ⟨rfl,rfl,rfl,rfl,fun i h₁ h₂=>pin_vs00 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 2 rfl) hz i h₁ h₂⟩
  · exact False.elim (reject_c_vs01 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (heven 2 rfl) hz)
  · exact False.elim (reject_c_vs10 z (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) (heven 2 rfl) hz)
  · exact False.elim (reject_c_vs11 z (hC rfl) (hpre 1 (by decide)) (hpre 0 (by decide)) hodd (hU rfl) (heven 2 rfl) hz)
#print axioms ninth_table_3
end
end MultiplicationBudget.BReflection.Ninth

