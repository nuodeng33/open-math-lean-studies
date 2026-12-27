import FirstPoleTiedRowOps
import FirstPoleTiedCompress
import FirstPoleTiedEmit
import BReflection.TransferResidueConsumer
import FirstPoleTiedExtra001

/-! Comparison with all original coordinates of ab11. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

open Ninth (chartVal)

def ab11Slot : Fin 11 → Fin (8+2) := ![1,2,3,4,5,6,7,1,1,8,9]
def ab11Polys := triangular false (rows true true)
def ab11Original := readAt (unpackSPoly 38) TransferExtra.sys001_reflection_balanced_complete_ab11_orig

theorem ab11Check0 : compareRows ab11Slot (ab11Polys 0) (ab11Original 0)=true := by
  decide +kernel
theorem ab11Check1 : compareRows ab11Slot (ab11Polys 1) (ab11Original 1)=true := by
  decide +kernel
theorem ab11Check2 : compareRows ab11Slot (ab11Polys 2) (ab11Original 2)=true := by
  decide +kernel
theorem ab11Check3 : compareRows ab11Slot (ab11Polys 3) (ab11Original 3)=true := by
  decide +kernel
theorem ab11Check4 : compareRows ab11Slot (ab11Polys 4) (ab11Original 4)=true := by
  decide +kernel
theorem ab11Check5 : compareRows ab11Slot (ab11Polys 5) (ab11Original 5)=true := by
  decide +kernel
theorem ab11Check6 : compareRows ab11Slot (ab11Polys 6) (ab11Original 6)=true := by
  decide +kernel
theorem ab11Check7 : compareRows ab11Slot (ab11Polys 7) (ab11Original 7)=true := by
  decide +kernel
theorem ab11Check8 : compareRows ab11Slot (ab11Polys 8) (ab11Original 8)=true := by
  decide +kernel
theorem ab11Check9 : compareRows ab11Slot (ab11Polys 9) (ab11Original 9)=true := by
  decide +kernel
theorem ab11Check10 : compareRows ab11Slot (ab11Polys 10) (ab11Original 10)=true := by
  decide +kernel

#print axioms ab11Check0
#print axioms ab11Check1
#print axioms ab11Check2
#print axioms ab11Check3
#print axioms ab11Check4
#print axioms ab11Check5
#print axioms ab11Check6
#print axioms ab11Check7
#print axioms ab11Check8
#print axioms ab11Check9
#print axioms ab11Check10

theorem ab11Check (j : Fin 11) : compareRows ab11Slot (ab11Polys j) (ab11Original j)=true := by
  fin_cases j
  · exact ab11Check0
  · exact ab11Check1
  · exact ab11Check2
  · exact ab11Check3
  · exact ab11Check4
  · exact ab11Check5
  · exact ab11Check6
  · exact ab11Check7
  · exact ab11Check8
  · exact ab11Check9
  · exact ab11Check10

theorem reject_ab11 {K : Type} [Field K] [CharP K 31] (y : Fin 11 → K)
    (h0 : y 0=1) (h7 : y 7=1) (h8 : y 8=1) (e : ∀ j,evalTerms (rows true true j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 1,y 2,y 3,y 4,y 5,y 6,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ ab11Slot := by
    funext i
    fin_cases i
    · exact h0
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h7
    · exact h8
    · rfl
    · rfl
  have eq : ∀ j,evalTerms (ab11Polys j) y=0 := triangular_zero false _ y e
  rw [he] at eq
  have h := compare_sound ab11Slot ab11Polys ab11Original ab11Check x eq
  have sz : TransferExtra.sys001_reflection_balanced_complete_ab11_orig.length=11 := by decide +kernel
  have g := all_rows (n:=8) x sz (unpackSPoly 38) h
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  exact rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=38) TransferExtra.sys001_reflection_balanced_complete_ab11_orig x g TransferExtra.sys001_reflection_balanced_complete_ab11_unit_ideal

#print axioms ab11Check
#print axioms reject_ab11
end
end MultiplicationBudget.BReflection.Balanced.Central
