import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region q after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qxsb11 : Mode := ⟨true,true,true,true⟩
def slot_qxsb11 : Fin 11 → Fin (3+2) := ![0,1,0,0,2,1,3,1,1,1,4]

theorem consume_qxsb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsb11 j) (chartVal x ∘ slot_qxsb11)=0) : False := by
  have hd : digitCheck slot_qxsb11 (face mode_qxsb11 5)=true := by decide +kernel
  have hm : packedRow slot_qxsb11 (face mode_qxsb11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qxsb11 (face mode_qxsb11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qxsb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 4,y 6,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsb11 x hz

#print axioms reject_qxsb11

def mode_qxsg00 : Mode := ⟨true,true,false,false⟩
def slot_qxsg00 : Fin 11 → Fin (4+2) := ![0,0,0,0,1,1,2,3,4,1,5]

theorem consume_qxsg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsg00 j) (chartVal x ∘ slot_qxsg00)=0) : False := by
  have hd : digitCheck slot_qxsg00 (face mode_qxsg00 1)=true := by decide +kernel
  have hm : packedRow slot_qxsg00 (face mode_qxsg00 1)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxsg00 (face mode_qxsg00 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxsg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 6,y 7,y 8,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsg00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · rfl
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsg00 x hz

#print axioms reject_qxsg00

def mode_qxsg01 : Mode := ⟨true,true,false,true⟩
def slot_qxsg01 : Fin 11 → Fin (3+2) := ![0,0,0,0,1,1,2,3,1,1,4]

theorem consume_qxsg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsg01 j) (chartVal x ∘ slot_qxsg01)=0) : False := by
  have hd : digitCheck slot_qxsg01 (face mode_qxsg01 1)=true := by decide +kernel
  have hm : packedRow slot_qxsg01 (face mode_qxsg01 1)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxsg01 (face mode_qxsg01 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxsg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 6,y 7,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsg01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsg01 x hz

#print axioms reject_qxsg01

def mode_qxsg10 : Mode := ⟨true,true,true,false⟩
def slot_qxsg10 : Fin 11 → Fin (3+2) := ![0,0,0,0,1,1,2,1,3,1,4]

theorem consume_qxsg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsg10 j) (chartVal x ∘ slot_qxsg10)=0) : False := by
  have hd : digitCheck slot_qxsg10 (face mode_qxsg10 2)=true := by decide +kernel
  have hm : packedRow slot_qxsg10 (face mode_qxsg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxsg10 (face mode_qxsg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxsg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 6,y 8,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsg10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsg10 x hz

#print axioms reject_qxsg10

def mode_qxsg11 : Mode := ⟨true,true,true,true⟩
def slot_qxsg11 : Fin 11 → Fin (2+2) := ![0,0,0,0,1,1,2,1,1,1,3]

theorem consume_qxsg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsg11 j) (chartVal x ∘ slot_qxsg11)=0) : False := by
  have hd : digitCheck slot_qxsg11 (face mode_qxsg11 2)=true := by decide +kernel
  have hm : packedRow slot_qxsg11 (face mode_qxsg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxsg11 (face mode_qxsg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxsg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 6,y 10] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsg11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsg11 x hz

#print axioms reject_qxsg11

def mode_qxsr00 : Mode := ⟨true,true,false,false⟩
def slot_qxsr00 : Fin 11 → Fin (3+2) := ![0,0,0,0,0,1,2,3,4,1,1]

theorem consume_qxsr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsr00 j) (chartVal x ∘ slot_qxsr00)=0) : False := by
  have hd : digitCheck slot_qxsr00 (face mode_qxsr00 1)=true := by decide +kernel
  have hm : packedRow slot_qxsr00 (face mode_qxsr00 1)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxsr00 (face mode_qxsr00 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxsr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxsr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 6,y 7,y 8] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · rfl
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qxsr00 x hz

#print axioms reject_qxsr00

def mode_qxsr01 : Mode := ⟨true,true,false,true⟩
def slot_qxsr01 : Fin 11 → Fin (2+2) := ![0,0,0,0,0,1,2,3,1,1,1]

theorem consume_qxsr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsr01 j) (chartVal x ∘ slot_qxsr01)=0) : False := by
  have hd : digitCheck slot_qxsr01 (face mode_qxsr01 1)=true := by decide +kernel
  have hm : packedRow slot_qxsr01 (face mode_qxsr01 1)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxsr01 (face mode_qxsr01 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxsr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=1) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxsr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 6,y 7] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsr01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · rfl
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qxsr01 x hz

#print axioms reject_qxsr01

def mode_qxsr10 : Mode := ⟨true,true,true,false⟩
def slot_qxsr10 : Fin 11 → Fin (2+2) := ![0,0,0,0,0,1,2,1,3,1,1]

theorem consume_qxsr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsr10 j) (chartVal x ∘ slot_qxsr10)=0) : False := by
  have hd : digitCheck slot_qxsr10 (face mode_qxsr10 4)=true := by decide +kernel
  have hm : packedRow slot_qxsr10 (face mode_qxsr10 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qxsr10 (face mode_qxsr10 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qxsr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxsr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 6,y 8] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsr10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qxsr10 x hz

#print axioms reject_qxsr10

def mode_qxsr11 : Mode := ⟨true,true,true,true⟩
def slot_qxsr11 : Fin 11 → Fin (1+2) := ![0,0,0,0,0,1,2,1,1,1,1]

theorem consume_qxsr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsr11 j) (chartVal x ∘ slot_qxsr11)=0) : False := by
  have hd : digitCheck slot_qxsr11 (face mode_qxsr11 5)=true := by decide +kernel
  have hm : packedRow slot_qxsr11 (face mode_qxsr11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qxsr11 (face mode_qxsr11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qxsr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxsr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 1 then (![y 6] : Fin 1 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsr11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qxsr11 x hz

#print axioms reject_qxsr11

end
end MultiplicationBudget.BReflection.Balanced
