import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region q after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qxar01 : Mode := ⟨true,true,false,true⟩
def slot_qxar01 : Fin 11 → Fin (4+2) := ![1,0,0,2,0,1,3,4,1,5,1]

theorem consume_qxar01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxar01 j) (chartVal x ∘ slot_qxar01)=0) : False := by
  have hd : digitCheck slot_qxar01 (face mode_qxar01 2)=true := by decide +kernel
  have hm : packedRow slot_qxar01 (face mode_qxar01 2)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxar01 (face mode_qxar01 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxar01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxar01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 3,y 6,y 7,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar01 := by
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
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxar01 x hz

#print axioms reject_qxar01

def mode_qxar11 : Mode := ⟨true,true,true,true⟩
def slot_qxar11 : Fin 11 → Fin (3+2) := ![1,0,0,2,0,1,3,1,1,4,1]

theorem consume_qxar11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxar11 j) (chartVal x ∘ slot_qxar11)=0) : False := by
  have hd : digitCheck slot_qxar11 (face mode_qxar11 6)=true := by decide +kernel
  have hm : packedRow slot_qxar11 (face mode_qxar11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qxar11 (face mode_qxar11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qxar11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxar11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 3,y 6,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar11 := by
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
    · exact c10
  rw [he] at hz
  exact consume_qxar11 x hz

#print axioms reject_qxar11

def mode_qxfb10 : Mode := ⟨true,true,true,false⟩
def slot_qxfb10 : Fin 11 → Fin (5+2) := ![0,1,0,1,2,1,3,1,4,5,6]

theorem consume_qxfb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfb10 j) (chartVal x ∘ slot_qxfb10)=0) : False := by
  have hd : digitCheck slot_qxfb10 (face mode_qxfb10 1)=true := by decide +kernel
  have hm : packedRow slot_qxfb10 (face mode_qxfb10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxfb10 (face mode_qxfb10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxfb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qxfb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfb10 := by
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
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfb10 x hz

#print axioms reject_qxfb10

def mode_qxfb11 : Mode := ⟨true,true,true,true⟩
def slot_qxfb11 : Fin 11 → Fin (4+2) := ![0,1,0,1,2,1,3,1,1,4,5]

theorem consume_qxfb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfb11 j) (chartVal x ∘ slot_qxfb11)=0) : False := by
  have hd : digitCheck slot_qxfb11 (face mode_qxfb11 1)=true := by decide +kernel
  have hm : packedRow slot_qxfb11 (face mode_qxfb11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxfb11 (face mode_qxfb11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxfb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxfb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 4,y 6,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfb11 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfb11 x hz

#print axioms reject_qxfb11

def mode_qxfg00 : Mode := ⟨true,true,false,false⟩
def slot_qxfg00 : Fin 11 → Fin (5+2) := ![0,0,0,1,1,1,2,3,4,5,6]

theorem consume_qxfg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfg00 j) (chartVal x ∘ slot_qxfg00)=0) : False := by
  have hd : digitCheck slot_qxfg00 (face mode_qxfg00 0)=true := by decide +kernel
  have hm : packedRow slot_qxfg00 (face mode_qxfg00 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qxfg00 (face mode_qxfg00 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qxfg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=1)
    (hz : ∀ j,evalTerms (face mode_qxfg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 6,y 7,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfg00 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfg00 x hz

#print axioms reject_qxfg00

def mode_qxfg01 : Mode := ⟨true,true,false,true⟩
def slot_qxfg01 : Fin 11 → Fin (4+2) := ![0,0,0,1,1,1,2,3,1,4,5]

theorem consume_qxfg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfg01 j) (chartVal x ∘ slot_qxfg01)=0) : False := by
  have hd : digitCheck slot_qxfg01 (face mode_qxfg01 0)=true := by decide +kernel
  have hm : packedRow slot_qxfg01 (face mode_qxfg01 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qxfg01 (face mode_qxfg01 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qxfg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxfg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 6,y 7,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfg01 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfg01 x hz

#print axioms reject_qxfg01

def mode_qxfg10 : Mode := ⟨true,true,true,false⟩
def slot_qxfg10 : Fin 11 → Fin (4+2) := ![0,0,0,1,1,1,2,1,3,4,5]

theorem consume_qxfg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfg10 j) (chartVal x ∘ slot_qxfg10)=0) : False := by
  have hd : digitCheck slot_qxfg10 (face mode_qxfg10 0)=true := by decide +kernel
  have hm : packedRow slot_qxfg10 (face mode_qxfg10 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qxfg10 (face mode_qxfg10 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qxfg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qxfg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 6,y 8,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfg10 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfg10 x hz

#print axioms reject_qxfg10

def mode_qxfg11 : Mode := ⟨true,true,true,true⟩
def slot_qxfg11 : Fin 11 → Fin (3+2) := ![0,0,0,1,1,1,2,1,1,3,4]

theorem consume_qxfg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfg11 j) (chartVal x ∘ slot_qxfg11)=0) : False := by
  have hd : digitCheck slot_qxfg11 (face mode_qxfg11 0)=true := by decide +kernel
  have hm : packedRow slot_qxfg11 (face mode_qxfg11 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qxfg11 (face mode_qxfg11 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qxfg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxfg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 6,y 9,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfg11 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfg11 x hz

#print axioms reject_qxfg11

def mode_qxfr00 : Mode := ⟨true,true,false,false⟩
def slot_qxfr00 : Fin 11 → Fin (4+2) := ![0,0,0,1,0,1,2,3,4,5,1]

theorem consume_qxfr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfr00 j) (chartVal x ∘ slot_qxfr00)=0) : False := by
  have hd : digitCheck slot_qxfr00 (face mode_qxfr00 2)=true := by decide +kernel
  have hm : packedRow slot_qxfr00 (face mode_qxfr00 2)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxfr00 (face mode_qxfr00 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxfr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxfr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 6,y 7,y 8,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfr00 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxfr00 x hz

#print axioms reject_qxfr00

def mode_qxfr01 : Mode := ⟨true,true,false,true⟩
def slot_qxfr01 : Fin 11 → Fin (3+2) := ![0,0,0,1,0,1,2,3,1,4,1]

theorem consume_qxfr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfr01 j) (chartVal x ∘ slot_qxfr01)=0) : False := by
  have hd : digitCheck slot_qxfr01 (face mode_qxfr01 2)=true := by decide +kernel
  have hm : packedRow slot_qxfr01 (face mode_qxfr01 2)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxfr01 (face mode_qxfr01 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxfr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxfr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 6,y 7,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfr01 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxfr01 x hz

#print axioms reject_qxfr01

def mode_qxfr10 : Mode := ⟨true,true,true,false⟩
def slot_qxfr10 : Fin 11 → Fin (3+2) := ![0,0,0,1,0,1,2,1,3,4,1]

theorem consume_qxfr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfr10 j) (chartVal x ∘ slot_qxfr10)=0) : False := by
  have hd : digitCheck slot_qxfr10 (face mode_qxfr10 1)=true := by decide +kernel
  have hm : packedRow slot_qxfr10 (face mode_qxfr10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxfr10 (face mode_qxfr10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxfr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxfr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 6,y 8,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfr10 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxfr10 x hz

#print axioms reject_qxfr10

def mode_qxfr11 : Mode := ⟨true,true,true,true⟩
def slot_qxfr11 : Fin 11 → Fin (2+2) := ![0,0,0,1,0,1,2,1,1,3,1]

theorem consume_qxfr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfr11 j) (chartVal x ∘ slot_qxfr11)=0) : False := by
  have hd : digitCheck slot_qxfr11 (face mode_qxfr11 1)=true := by decide +kernel
  have hm : packedRow slot_qxfr11 (face mode_qxfr11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qxfr11 (face mode_qxfr11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qxfr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qxfr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 6,y 9] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfr11 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxfr11 x hz

#print axioms reject_qxfr11

def mode_qxsb00 : Mode := ⟨true,true,false,false⟩
def slot_qxsb00 : Fin 11 → Fin (5+2) := ![0,1,0,0,2,1,3,4,5,1,6]

theorem consume_qxsb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsb00 j) (chartVal x ∘ slot_qxsb00)=0) : False := by
  have hd : digitCheck slot_qxsb00 (face mode_qxsb00 1)=true := by decide +kernel
  have hm : packedRow slot_qxsb00 (face mode_qxsb00 1)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxsb00 (face mode_qxsb00 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxsb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 7,y 8,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · rfl
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsb00 x hz

#print axioms reject_qxsb00

def mode_qxsb01 : Mode := ⟨true,true,false,true⟩
def slot_qxsb01 : Fin 11 → Fin (4+2) := ![0,1,0,0,2,1,3,4,1,1,5]

theorem consume_qxsb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxsb01 j) (chartVal x ∘ slot_qxsb01)=0) : False := by
  have hd : digitCheck slot_qxsb01 (face mode_qxsb01 1)=true := by decide +kernel
  have hm : packedRow slot_qxsb01 (face mode_qxsb01 1)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_qxsb01 (face mode_qxsb01 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_qxsb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qxsb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 4,y 6,y 7,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsb01 x hz

#print axioms reject_qxsb01

end
end MultiplicationBudget.BReflection.Balanced
