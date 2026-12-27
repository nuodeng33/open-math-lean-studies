import BReflection.NinthTableDef
import BReflection.NinthArchiveMap01
import BReflection.NinthArchiveMap02
import BReflection.TransferResidueConsumer

/-! Last six entries of the 72-case ninth-degree table. Keep their
individual original ideal memberships explicit in this reduction. -/
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2300000

def ideal_111 := (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ rawIdeal 31 9 512 orig_a111

theorem apply_111 (h : ideal_111) {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hc : TableCuts z 0 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 0 false false) j) z=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have ha : z 0=1 := hc.1
  let x : ℕ → K := fun j => if h : j<9 then
    (![z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9] : Fin 9 → K) ⟨j,h⟩ else 0
  have he : chartVal x ∘ slot_a111=z := by
    funext j
    fin_cases j <;> norm_num [chartVal,x,slot_a111,Function.comp_apply,ha]
  apply rawIdeal_unit_no_solution (p:=31) (n:=9) (uFuel:=512) orig_a111 x _ h
  apply kills_a111
  rw [he]
  exact hz

def ideal_103 := (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ rawIdeal 31 8 512 orig_a103

theorem apply_103 (h : ideal_103) {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hc : TableCuts z 1 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 1 false false) j) z=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have ha : z 0=1 := hc.1
  have hb : z 1=1 := hc.2.2.1 0 (by decide)
  let x : ℕ → K := fun j => if h : j<8 then
    (![z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9] : Fin 8 → K) ⟨j,h⟩ else 0
  have he : chartVal x ∘ slot_a103=z := by
    funext j
    fin_cases j <;> norm_num [chartVal,x,slot_a103,Function.comp_apply,ha,hb]
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=512) orig_a103 x _ h
  apply kills_a103
  rw [he]
  exact hz

def ideal_144 := (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ rawIdeal 31 8 512 orig_a144

theorem apply_144 (h : ideal_144) {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hc : TableCuts z 2 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 2 false false) j) z=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have ha : z 0=1 := hc.1
  have hb : z 4=1 := hc.2.2.1 1 (by decide)
  let x : ℕ → K := fun j => if h : j<8 then
    (![z 1,z 2,z 3,z 5,z 6,z 7,z 8,z 9] : Fin 8 → K) ⟨j,h⟩ else 0
  have he : chartVal x ∘ slot_a144=z := by
    funext j
    fin_cases j <;> norm_num [chartVal,x,slot_a144,Function.comp_apply,ha,hb]
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=512) orig_a144 x _ h
  apply kills_a144
  rw [he]
  exact hz

def ideal_134 := (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ rawIdeal 31 8 512 orig_a134

theorem apply_134 (h : ideal_134) {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hc : TableCuts z 3 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 3 false false) j) z=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have ha : z 0=1 := hc.1
  have hb : z 3=1 := hc.2.2.1 2 (by decide)
  let x : ℕ → K := fun j => if h : j<8 then
    (![z 1,z 2,z 4,z 5,z 6,z 7,z 8,z 9] : Fin 8 → K) ⟨j,h⟩ else 0
  have he : chartVal x ∘ slot_a134=z := by
    funext j
    fin_cases j <;> norm_num [chartVal,x,slot_a134,Function.comp_apply,ha,hb]
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=512) orig_a134 x _ h
  apply kills_a134
  rw [he]
  exact hz

def ideal_128 := (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ rawIdeal 31 8 512 orig_a128

theorem apply_128 (h : ideal_128) {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hc : TableCuts z 4 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 4 false false) j) z=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have ha : z 0=1 := hc.1
  have hb : z 5=1 := hc.2.2.1 3 (by decide)
  let x : ℕ → K := fun j => if h : j<8 then
    (![z 1,z 2,z 3,z 4,z 6,z 7,z 8,z 9] : Fin 8 → K) ⟨j,h⟩ else 0
  have he : chartVal x ∘ slot_a128=z := by
    funext j
    fin_cases j <;> norm_num [chartVal,x,slot_a128,Function.comp_apply,ha,hb]
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=512) orig_a128 x _ h
  apply kills_a128
  rw [he]
  exact hz

def ideal_122 := (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ rawIdeal 31 8 512 orig_a122

theorem apply_122 (h : ideal_122) {K : Type*} [Field K] [CharP K 31] (z : Fin 10 → K)
    (hc : TableCuts z 5 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode 5 false false) j) z=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have ha : z 0=1 := hc.1
  have hb : z 9=1 := hc.2.2.1 4 (by decide)
  let x : ℕ → K := fun j => if h : j<8 then
    (![z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8] : Fin 8 → K) ⟨j,h⟩ else 0
  have he : chartVal x ∘ slot_a122=z := by
    funext j
    fin_cases j <;> norm_num [chartVal,x,slot_a122,Function.comp_apply,ha,hb]
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=512) orig_a122 x _ h
  apply kills_a122
  rw [he]
  exact hz

def SixInputs := ideal_111 ∧ ideal_103 ∧ ideal_144 ∧ ideal_134 ∧ ideal_128 ∧ ideal_122

theorem six_last_cases (h : SixInputs) {K : Type*} [Field K] [CharP K 31]
    (e : Fin 6) (z : Fin 10 → K) (hc : TableCuts z e 0 false false)
    (hz : ∀ j,evalTerms (chartTerms (tableMode e false false) j) z=0) : False := by
  obtain ⟨h111,h103,h144,h134,h128,h122⟩ := h
  fin_cases e
  · exact apply_111 h111 z hc hz
  · exact apply_103 h103 z hc hz
  · exact apply_144 h144 z hc hz
  · exact apply_134 h134 z hc hz
  · exact apply_128 h128 z hc hz
  · exact apply_122 h122 z hc hz

#print axioms six_last_cases
end
end MultiplicationBudget.BReflection.Ninth
