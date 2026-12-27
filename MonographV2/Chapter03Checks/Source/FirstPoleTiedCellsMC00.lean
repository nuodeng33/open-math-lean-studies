import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region m after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_mg10 : Mode := ⟨false,false,true,false⟩
def slot_mg10 : Fin 11 → Fin (7+2) := ![0,0,2,3,1,4,5,1,6,7,8]

theorem consume_mg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mg10 j) (chartVal x ∘ slot_mg10)=0) : False := by
  have hd : digitCheck slot_mg10 (face mode_mg10 2)=true := by decide +kernel
  have hm : packedRow slot_mg10 (face mode_mg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_mg10 (face mode_mg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_mg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_mg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 3,y 5,y 6,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mg10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_mg10 x hz

#print axioms reject_mg10

def mode_mg11 : Mode := ⟨false,false,true,true⟩
def slot_mg11 : Fin 11 → Fin (6+2) := ![0,0,2,3,1,4,5,1,1,6,7]

theorem consume_mg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mg11 j) (chartVal x ∘ slot_mg11)=0) : False := by
  have hd : digitCheck slot_mg11 (face mode_mg11 2)=true := by decide +kernel
  have hm : packedRow slot_mg11 (face mode_mg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_mg11 (face mode_mg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_mg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_mg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 3,y 5,y 6,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mg11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_mg11 x hz

#print axioms reject_mg11

def mode_mr01 : Mode := ⟨false,false,false,true⟩
def slot_mr01 : Fin 11 → Fin (6+2) := ![0,0,2,3,0,4,5,6,1,7,1]

theorem consume_mr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mr01 j) (chartVal x ∘ slot_mr01)=0) : False := by
  have hd : digitCheck slot_mr01 (face mode_mr01 6)=true := by decide +kernel
  have hm : packedRow slot_mr01 (face mode_mr01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_mr01 (face mode_mr01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_mr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=0) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_mr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 3,y 5,y 6,y 7,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mr01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_mr01 x hz

#print axioms reject_mr01

def mode_mr11 : Mode := ⟨false,false,true,true⟩
def slot_mr11 : Fin 11 → Fin (5+2) := ![0,0,2,3,0,4,5,1,1,6,1]

theorem consume_mr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mr11 j) (chartVal x ∘ slot_mr11)=0) : False := by
  have hd : digitCheck slot_mr11 (face mode_mr11 6)=true := by decide +kernel
  have hm : packedRow slot_mr11 (face mode_mr11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_mr11 (face mode_mr11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_mr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_mr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 3,y 5,y 6,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mr11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_mr11 x hz

#print axioms reject_mr11

end
end MultiplicationBudget.BReflection.Balanced
