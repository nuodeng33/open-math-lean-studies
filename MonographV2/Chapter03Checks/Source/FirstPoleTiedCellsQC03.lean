import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region q after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qtsb11 : Mode := ⟨true,true,true,true⟩
def slot_qtsb11 : Fin 11 → Fin (2+2) := ![0,1,0,0,2,0,1,1,1,1,3]

theorem consume_qtsb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsb11 j) (chartVal x ∘ slot_qtsb11)=0) : False := by
  have hd : digitCheck slot_qtsb11 (face mode_qtsb11 5)=true := by decide +kernel
  have hm : packedRow slot_qtsb11 (face mode_qtsb11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsb11 (face mode_qtsb11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 4,y 10] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsb11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsb11 x hz

#print axioms reject_qtsb11

def mode_qtsg00 : Mode := ⟨true,true,false,false⟩
def slot_qtsg00 : Fin 11 → Fin (3+2) := ![0,0,0,0,1,0,1,2,3,1,4]

theorem consume_qtsg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsg00 j) (chartVal x ∘ slot_qtsg00)=0) : False := by
  have hd : digitCheck slot_qtsg00 (face mode_qtsg00 7)=true := by decide +kernel
  have hm : packedRow slot_qtsg00 (face mode_qtsg00 7)=[(0,24)] := by decide +kernel
  have b := packedRow_eval slot_qtsg00 (face mode_qtsg00 7) x (digitCheck_sound _ _ hd)
  rw [hm,hz 7] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (24:ℕ)) ((CharP.cast_eq_zero_iff K 31 24).mp b)

theorem reject_qtsg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 7,y 8,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsg00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsg00 x hz

#print axioms reject_qtsg00

def mode_qtsg01 : Mode := ⟨true,true,false,true⟩
def slot_qtsg01 : Fin 11 → Fin (2+2) := ![0,0,0,0,1,0,1,2,1,1,3]

theorem consume_qtsg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsg01 j) (chartVal x ∘ slot_qtsg01)=0) : False := by
  have hd : digitCheck slot_qtsg01 (face mode_qtsg01 5)=true := by decide +kernel
  have hm : packedRow slot_qtsg01 (face mode_qtsg01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsg01 (face mode_qtsg01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 7,y 10] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsg01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsg01 x hz

#print axioms reject_qtsg01

def mode_qtsg10 : Mode := ⟨true,true,true,false⟩
def slot_qtsg10 : Fin 11 → Fin (2+2) := ![0,0,0,0,1,0,1,1,2,1,3]

theorem consume_qtsg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsg10 j) (chartVal x ∘ slot_qtsg10)=0) : False := by
  have hd : digitCheck slot_qtsg10 (face mode_qtsg10 2)=true := by decide +kernel
  have hm : packedRow slot_qtsg10 (face mode_qtsg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtsg10 (face mode_qtsg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtsg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 8,y 10] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsg10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsg10 x hz

#print axioms reject_qtsg10

def mode_qtsg11 : Mode := ⟨true,true,true,true⟩
def slot_qtsg11 : Fin 11 → Fin (1+2) := ![0,0,0,0,1,0,1,1,1,1,2]

theorem consume_qtsg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsg11 j) (chartVal x ∘ slot_qtsg11)=0) : False := by
  have hd : digitCheck slot_qtsg11 (face mode_qtsg11 2)=true := by decide +kernel
  have hm : packedRow slot_qtsg11 (face mode_qtsg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtsg11 (face mode_qtsg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtsg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 1 then (![y 10] : Fin 1 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsg11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsg11 x hz

#print axioms reject_qtsg11

def mode_qtsr00 : Mode := ⟨true,true,false,false⟩
def slot_qtsr00 : Fin 11 → Fin (2+2) := ![0,0,0,0,0,0,1,2,3,1,1]

theorem consume_qtsr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsr00 j) (chartVal x ∘ slot_qtsr00)=0) : False := by
  have hd : digitCheck slot_qtsr00 (face mode_qtsr00 4)=true := by decide +kernel
  have hm : packedRow slot_qtsr00 (face mode_qtsr00 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsr00 (face mode_qtsr00 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtsr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 7,y 8] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qtsr00 x hz

#print axioms reject_qtsr00

def mode_qtsr01 : Mode := ⟨true,true,false,true⟩
def slot_qtsr01 : Fin 11 → Fin (1+2) := ![0,0,0,0,0,0,1,2,1,1,1]

theorem consume_qtsr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsr01 j) (chartVal x ∘ slot_qtsr01)=0) : False := by
  have hd : digitCheck slot_qtsr01 (face mode_qtsr01 5)=true := by decide +kernel
  have hm : packedRow slot_qtsr01 (face mode_qtsr01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsr01 (face mode_qtsr01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtsr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 1 then (![y 7] : Fin 1 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsr01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qtsr01 x hz

#print axioms reject_qtsr01

def mode_qtsr10 : Mode := ⟨true,true,true,false⟩
def slot_qtsr10 : Fin 11 → Fin (1+2) := ![0,0,0,0,0,0,1,1,2,1,1]

theorem consume_qtsr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsr10 j) (chartVal x ∘ slot_qtsr10)=0) : False := by
  have hd : digitCheck slot_qtsr10 (face mode_qtsr10 4)=true := by decide +kernel
  have hm : packedRow slot_qtsr10 (face mode_qtsr10 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsr10 (face mode_qtsr10 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtsr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 1 then (![y 8] : Fin 1 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsr10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qtsr10 x hz

#print axioms reject_qtsr10

def mode_qtsr11 : Mode := ⟨true,true,true,true⟩
def slot_qtsr11 : Fin 11 → Fin (0+2) := ![0,0,0,0,0,0,1,1,1,1,1]

theorem consume_qtsr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsr11 j) (chartVal x ∘ slot_qtsr11)=0) : False := by
  have hd : digitCheck slot_qtsr11 (face mode_qtsr11 5)=true := by decide +kernel
  have hm : packedRow slot_qtsr11 (face mode_qtsr11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsr11 (face mode_qtsr11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtsr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 0 then (![] : Fin 0 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsr11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_qtsr11 x hz

#print axioms reject_qtsr11

def mode_qxab01 : Mode := ⟨true,true,false,true⟩
def slot_qxab01 : Fin 11 → Fin (6+2) := ![1,1,0,2,3,1,4,5,1,6,7]

theorem consume_qxab01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxab01 j) (chartVal x ∘ slot_qxab01)=0) : False := by
  have hd : digitCheck slot_qxab01 (face mode_qxab01 4)=true := by decide +kernel
  have hm : packedRow slot_qxab01 (face mode_qxab01 4)=[(0,15)] := by decide +kernel
  have b := packedRow_eval slot_qxab01 (face mode_qxab01 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (15:ℕ)) ((CharP.cast_eq_zero_iff K 31 15).mp b)

theorem reject_qxab01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxab01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 6,y 7,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxab01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxab01 x hz

#print axioms reject_qxab01

def mode_qxab11 : Mode := ⟨true,true,true,true⟩
def slot_qxab11 : Fin 11 → Fin (5+2) := ![1,1,0,2,3,1,4,1,1,5,6]

theorem consume_qxab11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxab11 j) (chartVal x ∘ slot_qxab11)=0) : False := by
  have hd : digitCheck slot_qxab11 (face mode_qxab11 4)=true := by decide +kernel
  have hm : packedRow slot_qxab11 (face mode_qxab11 4)=[(0,15)] := by decide +kernel
  have b := packedRow_eval slot_qxab11 (face mode_qxab11 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (15:ℕ)) ((CharP.cast_eq_zero_iff K 31 15).mp b)

theorem reject_qxab11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxab11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 4,y 6,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxab11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxab11 x hz

#print axioms reject_qxab11

def mode_qxag10 : Mode := ⟨true,true,true,false⟩
def slot_qxag10 : Fin 11 → Fin (5+2) := ![1,0,0,2,1,1,3,1,4,5,6]

theorem consume_qxag10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxag10 j) (chartVal x ∘ slot_qxag10)=0) : False := by
  have hd : digitCheck slot_qxag10 (face mode_qxag10 2)=true := by decide +kernel
  have hm : packedRow slot_qxag10 (face mode_qxag10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxag10 (face mode_qxag10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxag10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qxag10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxag10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxag10 x hz

#print axioms reject_qxag10

def mode_qxag11 : Mode := ⟨true,true,true,true⟩
def slot_qxag11 : Fin 11 → Fin (4+2) := ![1,0,0,2,1,1,3,1,1,4,5]

theorem consume_qxag11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxag11 j) (chartVal x ∘ slot_qxag11)=0) : False := by
  have hd : digitCheck slot_qxag11 (face mode_qxag11 2)=true := by decide +kernel
  have hm : packedRow slot_qxag11 (face mode_qxag11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxag11 (face mode_qxag11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxag11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxag11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 3,y 6,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxag11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxag11 x hz

#print axioms reject_qxag11

def mode_qxar00 : Mode := ⟨true,true,false,false⟩
def slot_qxar00 : Fin 11 → Fin (5+2) := ![1,0,0,2,0,1,3,4,5,6,1]

theorem consume_qxar00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxar00 j) (chartVal x ∘ slot_qxar00)=0) : False := by
  have hd : digitCheck slot_qxar00 (face mode_qxar00 2)=true := by decide +kernel
  have hm : packedRow slot_qxar00 (face mode_qxar00 2)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxar00 (face mode_qxar00 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxar00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxar00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 7,y 8,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxar00 x hz

#print axioms reject_qxar00

end
end MultiplicationBudget.BReflection.Balanced
