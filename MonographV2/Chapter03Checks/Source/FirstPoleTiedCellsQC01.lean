import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region q after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdsg01 : Mode := ⟨true,true,false,true⟩
def slot_qdsg01 : Fin 11 → Fin (4+2) := ![0,0,1,0,1,2,3,4,1,1,5]

theorem consume_qdsg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsg01 j) (chartVal x ∘ slot_qdsg01)=0) : False := by
  have hd : digitCheck slot_qdsg01 (face mode_qdsg01 5)=true := by decide +kernel
  have hm : packedRow slot_qdsg01 (face mode_qdsg01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsg01 (face mode_qdsg01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 5,y 6,y 7,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsg01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsg01 x hz

#print axioms reject_qdsg01

def mode_qdsg10 : Mode := ⟨true,true,true,false⟩
def slot_qdsg10 : Fin 11 → Fin (4+2) := ![0,0,1,0,1,2,3,1,4,1,5]

theorem consume_qdsg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsg10 j) (chartVal x ∘ slot_qdsg10)=0) : False := by
  have hd : digitCheck slot_qdsg10 (face mode_qdsg10 2)=true := by decide +kernel
  have hm : packedRow slot_qdsg10 (face mode_qdsg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdsg10 (face mode_qdsg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdsg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=1) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 5,y 6,y 8,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsg10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsg10 x hz

#print axioms reject_qdsg10

def mode_qdsg11 : Mode := ⟨true,true,true,true⟩
def slot_qdsg11 : Fin 11 → Fin (3+2) := ![0,0,1,0,1,2,3,1,1,1,4]

theorem consume_qdsg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsg11 j) (chartVal x ∘ slot_qdsg11)=0) : False := by
  have hd : digitCheck slot_qdsg11 (face mode_qdsg11 2)=true := by decide +kernel
  have hm : packedRow slot_qdsg11 (face mode_qdsg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdsg11 (face mode_qdsg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdsg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 5,y 6,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsg11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsg11 x hz

#print axioms reject_qdsg11

def mode_qdsr00 : Mode := ⟨true,true,false,false⟩
def slot_qdsr00 : Fin 11 → Fin (4+2) := ![0,0,1,0,0,2,3,4,5,1,1]

theorem consume_qdsr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsr00 j) (chartVal x ∘ slot_qdsr00)=0) : False := by
  have hd : digitCheck slot_qdsr00 (face mode_qdsr00 4)=true := by decide +kernel
  have hm : packedRow slot_qdsr00 (face mode_qdsr00 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsr00 (face mode_qdsr00 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=0) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdsr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 5,y 6,y 7,y 8] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qdsr00 x hz

#print axioms reject_qdsr00

def mode_qdsr01 : Mode := ⟨true,true,false,true⟩
def slot_qdsr01 : Fin 11 → Fin (3+2) := ![0,0,1,0,0,2,3,4,1,1,1]

theorem consume_qdsr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsr01 j) (chartVal x ∘ slot_qdsr01)=0) : False := by
  have hd : digitCheck slot_qdsr01 (face mode_qdsr01 5)=true := by decide +kernel
  have hm : packedRow slot_qdsr01 (face mode_qdsr01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsr01 (face mode_qdsr01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=0) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdsr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 5,y 6,y 7] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsr01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qdsr01 x hz

#print axioms reject_qdsr01

def mode_qdsr10 : Mode := ⟨true,true,true,false⟩
def slot_qdsr10 : Fin 11 → Fin (3+2) := ![0,0,1,0,0,2,3,1,4,1,1]

theorem consume_qdsr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsr10 j) (chartVal x ∘ slot_qdsr10)=0) : False := by
  have hd : digitCheck slot_qdsr10 (face mode_qdsr10 4)=true := by decide +kernel
  have hm : packedRow slot_qdsr10 (face mode_qdsr10 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsr10 (face mode_qdsr10 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=0) (c7 : y 7=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdsr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 5,y 6,y 8] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsr10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qdsr10 x hz

#print axioms reject_qdsr10

def mode_qdsr11 : Mode := ⟨true,true,true,true⟩
def slot_qdsr11 : Fin 11 → Fin (2+2) := ![0,0,1,0,0,2,3,1,1,1,1]

theorem consume_qdsr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsr11 j) (chartVal x ∘ slot_qdsr11)=0) : False := by
  have hd : digitCheck slot_qdsr11 (face mode_qdsr11 5)=true := by decide +kernel
  have hm : packedRow slot_qdsr11 (face mode_qdsr11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsr11 (face mode_qdsr11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdsr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 5,y 6] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsr11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qdsr11 x hz

#print axioms reject_qdsr11

def mode_qtag01 : Mode := ⟨true,true,false,true⟩
def slot_qtag01 : Fin 11 → Fin (4+2) := ![1,0,0,2,1,0,1,3,1,4,5]

theorem consume_qtag01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtag01 j) (chartVal x ∘ slot_qtag01)=0) : False := by
  have hd : digitCheck slot_qtag01 (face mode_qtag01 9)=true := by decide +kernel
  have hm : packedRow slot_qtag01 (face mode_qtag01 9)=[(0,24)] := by decide +kernel
  have b := packedRow_eval slot_qtag01 (face mode_qtag01 9) x (digitCheck_sound _ _ hd)
  rw [hm,hz 9] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (24:ℕ)) ((CharP.cast_eq_zero_iff K 31 24).mp b)

theorem reject_qtag01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qtag01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 3,y 7,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtag01 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qtag01 x hz

#print axioms reject_qtag01

def mode_qtag10 : Mode := ⟨true,true,true,false⟩
def slot_qtag10 : Fin 11 → Fin (4+2) := ![1,0,0,2,1,0,1,1,3,4,5]

theorem consume_qtag10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtag10 j) (chartVal x ∘ slot_qtag10)=0) : False := by
  have hd : digitCheck slot_qtag10 (face mode_qtag10 2)=true := by decide +kernel
  have hm : packedRow slot_qtag10 (face mode_qtag10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtag10 (face mode_qtag10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtag10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qtag10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 3,y 8,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtag10 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qtag10 x hz

#print axioms reject_qtag10

def mode_qtag11 : Mode := ⟨true,true,true,true⟩
def slot_qtag11 : Fin 11 → Fin (3+2) := ![1,0,0,2,1,0,1,1,1,3,4]

theorem consume_qtag11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtag11 j) (chartVal x ∘ slot_qtag11)=0) : False := by
  have hd : digitCheck slot_qtag11 (face mode_qtag11 2)=true := by decide +kernel
  have hm : packedRow slot_qtag11 (face mode_qtag11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtag11 (face mode_qtag11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtag11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qtag11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 3,y 9,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtag11 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qtag11 x hz

#print axioms reject_qtag11

def mode_qtar00 : Mode := ⟨true,true,false,false⟩
def slot_qtar00 : Fin 11 → Fin (4+2) := ![1,0,0,2,0,0,1,3,4,5,1]

theorem consume_qtar00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtar00 j) (chartVal x ∘ slot_qtar00)=0) : False := by
  have hd : digitCheck slot_qtar00 (face mode_qtar00 9)=true := by decide +kernel
  have hm : packedRow slot_qtar00 (face mode_qtar00 9)=[(0,5)] := by decide +kernel
  have b := packedRow_eval slot_qtar00 (face mode_qtar00 9) x (digitCheck_sound _ _ hd)
  rw [hm,hz 9] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (5:ℕ)) ((CharP.cast_eq_zero_iff K 31 5).mp b)

theorem reject_qtar00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtar00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 3,y 7,y 8,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtar00 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qtar00 x hz

#print axioms reject_qtar00

def mode_qtar01 : Mode := ⟨true,true,false,true⟩
def slot_qtar01 : Fin 11 → Fin (3+2) := ![1,0,0,2,0,0,1,3,1,4,1]

theorem consume_qtar01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtar01 j) (chartVal x ∘ slot_qtar01)=0) : False := by
  have hd : digitCheck slot_qtar01 (face mode_qtar01 6)=true := by decide +kernel
  have hm : packedRow slot_qtar01 (face mode_qtar01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtar01 (face mode_qtar01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtar01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtar01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 3,y 7,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtar01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtar01 x hz

#print axioms reject_qtar01

def mode_qtar10 : Mode := ⟨true,true,true,false⟩
def slot_qtar10 : Fin 11 → Fin (3+2) := ![1,0,0,2,0,0,1,1,3,4,1]

theorem consume_qtar10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtar10 j) (chartVal x ∘ slot_qtar10)=0) : False := by
  have hd : digitCheck slot_qtar10 (face mode_qtar10 9)=true := by decide +kernel
  have hm : packedRow slot_qtar10 (face mode_qtar10 9)=[(0,5)] := by decide +kernel
  have b := packedRow_eval slot_qtar10 (face mode_qtar10 9) x (digitCheck_sound _ _ hd)
  rw [hm,hz 9] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (5:ℕ)) ((CharP.cast_eq_zero_iff K 31 5).mp b)

theorem reject_qtar10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtar10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 3,y 8,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtar10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtar10 x hz

#print axioms reject_qtar10

def mode_qtar11 : Mode := ⟨true,true,true,true⟩
def slot_qtar11 : Fin 11 → Fin (2+2) := ![1,0,0,2,0,0,1,1,1,3,1]

theorem consume_qtar11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtar11 j) (chartVal x ∘ slot_qtar11)=0) : False := by
  have hd : digitCheck slot_qtar11 (face mode_qtar11 6)=true := by decide +kernel
  have hm : packedRow slot_qtar11 (face mode_qtar11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtar11 (face mode_qtar11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtar11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtar11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 3,y 9] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtar11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtar11 x hz

#print axioms reject_qtar11

end
end MultiplicationBudget.BReflection.Balanced
