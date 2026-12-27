import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region p after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_pdg10 : Mode := ⟨false,true,true,false⟩
def slot_pdg10 : Fin 11 → Fin (7+2) := ![2,0,1,3,1,4,5,1,6,7,8]

theorem consume_pdg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdg10 j) (chartVal x ∘ slot_pdg10)=0) : False := by
  have hd : digitCheck slot_pdg10 (face mode_pdg10 2)=true := by decide +kernel
  have hm : packedRow slot_pdg10 (face mode_pdg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_pdg10 (face mode_pdg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_pdg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_pdg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 5,y 6,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdg10 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pdg10 x hz

#print axioms reject_pdg10

def mode_pdg11 : Mode := ⟨false,true,true,true⟩
def slot_pdg11 : Fin 11 → Fin (6+2) := ![2,0,1,3,1,4,5,1,1,6,7]

theorem consume_pdg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdg11 j) (chartVal x ∘ slot_pdg11)=0) : False := by
  have hd : digitCheck slot_pdg11 (face mode_pdg11 2)=true := by decide +kernel
  have hm : packedRow slot_pdg11 (face mode_pdg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_pdg11 (face mode_pdg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_pdg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pdg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 5,y 6,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdg11 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pdg11 x hz

#print axioms reject_pdg11

def mode_pdr01 : Mode := ⟨false,true,false,true⟩
def slot_pdr01 : Fin 11 → Fin (6+2) := ![2,0,1,3,0,4,5,6,1,7,1]

theorem consume_pdr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdr01 j) (chartVal x ∘ slot_pdr01)=0) : False := by
  have hd : digitCheck slot_pdr01 (face mode_pdr01 6)=true := by decide +kernel
  have hm : packedRow slot_pdr01 (face mode_pdr01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_pdr01 (face mode_pdr01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_pdr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pdr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 5,y 6,y 7,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdr01 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_pdr01 x hz

#print axioms reject_pdr01

def mode_pdr11 : Mode := ⟨false,true,true,true⟩
def slot_pdr11 : Fin 11 → Fin (5+2) := ![2,0,1,3,0,4,5,1,1,6,1]

theorem consume_pdr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdr11 j) (chartVal x ∘ slot_pdr11)=0) : False := by
  have hd : digitCheck slot_pdr11 (face mode_pdr11 6)=true := by decide +kernel
  have hm : packedRow slot_pdr11 (face mode_pdr11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_pdr11 (face mode_pdr11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_pdr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pdr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 5,y 6,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdr11 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_pdr11 x hz

#print axioms reject_pdr11

def mode_ptg01 : Mode := ⟨false,true,false,true⟩
def slot_ptg01 : Fin 11 → Fin (5+2) := ![2,0,0,3,1,0,1,4,1,5,6]

theorem consume_ptg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptg01 j) (chartVal x ∘ slot_ptg01)=0) : False := by
  have hd : digitCheck slot_ptg01 (face mode_ptg01 9)=true := by decide +kernel
  have hm : packedRow slot_ptg01 (face mode_ptg01 9)=[(0,24)] := by decide +kernel
  have b := packedRow_eval slot_ptg01 (face mode_ptg01 9) x (digitCheck_sound _ _ hd)
  rw [hm,hz 9] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (24:ℕ)) ((CharP.cast_eq_zero_iff K 31 24).mp b)

theorem reject_ptg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_ptg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 7,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptg01 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptg01 x hz

#print axioms reject_ptg01

def mode_ptg10 : Mode := ⟨false,true,true,false⟩
def slot_ptg10 : Fin 11 → Fin (5+2) := ![2,0,0,3,1,0,1,1,4,5,6]

theorem consume_ptg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptg10 j) (chartVal x ∘ slot_ptg10)=0) : False := by
  have hd : digitCheck slot_ptg10 (face mode_ptg10 2)=true := by decide +kernel
  have hm : packedRow slot_ptg10 (face mode_ptg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_ptg10 (face mode_ptg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_ptg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_ptg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptg10 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptg10 x hz

#print axioms reject_ptg10

def mode_ptg11 : Mode := ⟨false,true,true,true⟩
def slot_ptg11 : Fin 11 → Fin (4+2) := ![2,0,0,3,1,0,1,1,1,4,5]

theorem consume_ptg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptg11 j) (chartVal x ∘ slot_ptg11)=0) : False := by
  have hd : digitCheck slot_ptg11 (face mode_ptg11 2)=true := by decide +kernel
  have hm : packedRow slot_ptg11 (face mode_ptg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_ptg11 (face mode_ptg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_ptg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_ptg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 0,y 3,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptg11 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptg11 x hz

#print axioms reject_ptg11

def mode_ptr00 : Mode := ⟨false,true,false,false⟩
def slot_ptr00 : Fin 11 → Fin (5+2) := ![2,0,0,3,0,0,1,4,5,6,1]

theorem consume_ptr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptr00 j) (chartVal x ∘ slot_ptr00)=0) : False := by
  have hd : digitCheck slot_ptr00 (face mode_ptr00 9)=true := by decide +kernel
  have hm : packedRow slot_ptr00 (face mode_ptr00 9)=[(0,5)] := by decide +kernel
  have b := packedRow_eval slot_ptr00 (face mode_ptr00 9) x (digitCheck_sound _ _ hd)
  rw [hm,hz 9] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (5:ℕ)) ((CharP.cast_eq_zero_iff K 31 5).mp b)

theorem reject_ptr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_ptr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 7,y 8,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptr00 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_ptr00 x hz

#print axioms reject_ptr00

end
end MultiplicationBudget.BReflection.Balanced
