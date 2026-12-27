import FirstPoleTiedMainTop

/-! Comparison with all original coordinates of main. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

open Ninth (chartVal)

theorem mainCheck7 : compareRows mainSlot (mainPolys 7) (mainOriginal 7)=true := by
  decide +kernel
theorem mainCheck8 : compareRows mainSlot (mainPolys 8) (mainOriginal 8)=true := by
  decide +kernel
theorem mainCheck9 : compareRows mainSlot (mainPolys 9) (mainOriginal 9)=true := by
  decide +kernel
theorem mainCheck10 : compareRows mainSlot (mainPolys 10) (mainOriginal 10)=true := by
  decide +kernel

#print axioms mainCheck7
#print axioms mainCheck8
#print axioms mainCheck9
#print axioms mainCheck10

theorem mainCheck (j : Fin 11) : compareRows mainSlot (mainPolys j) (mainOriginal j)=true := by
  fin_cases j
  · exact mainCheck0
  · exact mainCheck1
  · exact mainCheck2
  · exact mainCheck3
  · exact mainCheck4
  · exact mainCheck5
  · exact mainCheck6
  · exact mainCheck7
  · exact mainCheck8
  · exact mainCheck9
  · exact mainCheck10

theorem reject_main {K : Type} [Field K] [CharP K 31] (unit : mainInput) (y : Fin 11 → K)
    (h0 : y 0=1) (e : ∀ j,evalTerms (rows false false j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 10 then (![y 2,y 5,y 3,y 1,y 4,y 7,y 6,y 9,y 10,y 8] : Fin 10 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ mainSlot := by
    funext i
    fin_cases i
    · exact h0
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have eq : ∀ j,evalTerms (mainPolys j) y=0 := triangular_zero true _ y e
  rw [he] at eq
  have h := compare_sound mainSlot mainPolys mainOriginal mainCheck x eq
  have sz : TransferWide.System019.orig.length=11 := by decide +kernel
  have g := all_rows (n:=10) x sz (TransferWide.unpackSPoly 2502) h
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply TransferWide.Reduction.unit_exclusion (p:=31) (n:=10) (fuel:=2502) (orig:=TransferWide.System019.orig) x _ unit
  intro v hv
  rw [wide_poly]
  exact g v hv

#print axioms mainCheck
#print axioms reject_main
end
end MultiplicationBudget.BReflection.Balanced.Central
