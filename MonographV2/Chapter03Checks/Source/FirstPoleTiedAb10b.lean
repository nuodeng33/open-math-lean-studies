import FirstPoleTiedAb10a

/-! Comparison with all original coordinates of ab10. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

open Ninth (chartVal)

theorem ab10Check7 : compareRows ab10Slot (ab10Polys 7) (ab10Original 7)=true := by
  decide +kernel
theorem ab10Check8 : compareRows ab10Slot (ab10Polys 8) (ab10Original 8)=true := by
  decide +kernel
theorem ab10Check9 : compareRows ab10Slot (ab10Polys 9) (ab10Original 9)=true := by
  decide +kernel
theorem ab10Check10 : compareRows ab10Slot (ab10Polys 10) (ab10Original 10)=true := by
  decide +kernel

#print axioms ab10Check7
#print axioms ab10Check8
#print axioms ab10Check9
#print axioms ab10Check10

theorem ab10Check (j : Fin 11) : compareRows ab10Slot (ab10Polys j) (ab10Original j)=true := by
  fin_cases j
  · exact ab10Check0
  · exact ab10Check1
  · exact ab10Check2
  · exact ab10Check3
  · exact ab10Check4
  · exact ab10Check5
  · exact ab10Check6
  · exact ab10Check7
  · exact ab10Check8
  · exact ab10Check9
  · exact ab10Check10

theorem reject_ab10 {K : Type} [Field K] [CharP K 31] (y : Fin 11 → K)
    (h0 : y 0=1) (h7 : y 7=1) (e : ∀ j,evalTerms (rows true false j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 9 then (![y 1,y 2,y 3,y 4,y 5,y 6,y 8,y 9,y 10] : Fin 9 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ ab10Slot := by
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
    · rfl
    · rfl
    · rfl
  have eq : ∀ j,evalTerms (ab10Polys j) y=0 := triangular_zero false _ y e
  rw [he] at eq
  have h := compare_sound ab10Slot ab10Polys ab10Original ab10Check x eq
  have sz : System000.orig.length=11 := by decide +kernel
  have g := all_rows (n:=9) x sz (unpackSPoly 2502) h
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  exact rawIdeal_unit_no_solution (p:=31) (n:=9) (uFuel:=2502) System000.orig x g System000.sys000_reflection_balanced_complete_ab10_unit_ideal

#print axioms ab10Check
#print axioms reject_ab10
end
end MultiplicationBudget.BReflection.Balanced.Central
