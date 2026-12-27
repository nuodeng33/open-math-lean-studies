import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region q after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qtfb01 : Mode := ⟨true,true,false,true⟩
def slot_qtfb01 : Fin 11 → Fin (4+2) := ![0,1,0,1,2,0,1,3,1,4,5]

theorem consume_qtfb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfb01 j) (chartVal x ∘ slot_qtfb01)=0) : False := by
  have hd : digitCheck slot_qtfb01 (face mode_qtfb01 8)=true := by decide +kernel
  have hm : packedRow slot_qtfb01 (face mode_qtfb01 8)=[(0,24)] := by decide +kernel
  have b := packedRow_eval slot_qtfb01 (face mode_qtfb01 8) x (digitCheck_sound _ _ hd)
  rw [hm,hz 8] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (24:ℕ)) ((CharP.cast_eq_zero_iff K 31 24).mp b)

theorem reject_qtfb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qtfb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 4,y 7,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfb01 x hz

#print axioms reject_qtfb01

def mode_qtfb10 : Mode := ⟨true,true,true,false⟩
def slot_qtfb10 : Fin 11 → Fin (4+2) := ![0,1,0,1,2,0,1,1,3,4,5]

theorem consume_qtfb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfb10 j) (chartVal x ∘ slot_qtfb10)=0) : False := by
  have hd : digitCheck slot_qtfb10 (face mode_qtfb10 1)=true := by decide +kernel
  have hm : packedRow slot_qtfb10 (face mode_qtfb10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtfb10 (face mode_qtfb10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtfb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qtfb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 4,y 8,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfb10 := by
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
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfb10 x hz

#print axioms reject_qtfb10

def mode_qtfb11 : Mode := ⟨true,true,true,true⟩
def slot_qtfb11 : Fin 11 → Fin (3+2) := ![0,1,0,1,2,0,1,1,1,3,4]

theorem consume_qtfb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfb11 j) (chartVal x ∘ slot_qtfb11)=0) : False := by
  have hd : digitCheck slot_qtfb11 (face mode_qtfb11 1)=true := by decide +kernel
  have hm : packedRow slot_qtfb11 (face mode_qtfb11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtfb11 (face mode_qtfb11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtfb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qtfb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 4,y 9,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfb11 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfb11 x hz

#print axioms reject_qtfb11

def mode_qtfg00 : Mode := ⟨true,true,false,false⟩
def slot_qtfg00 : Fin 11 → Fin (4+2) := ![0,0,0,1,1,0,1,2,3,4,5]

theorem consume_qtfg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfg00 j) (chartVal x ∘ slot_qtfg00)=0) : False := by
  have hd : digitCheck slot_qtfg00 (face mode_qtfg00 0)=true := by decide +kernel
  have hm : packedRow slot_qtfg00 (face mode_qtfg00 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qtfg00 (face mode_qtfg00 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qtfg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1)
    (hz : ∀ j,evalTerms (face mode_qtfg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 7,y 8,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfg00 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfg00 x hz

#print axioms reject_qtfg00

def mode_qtfg01 : Mode := ⟨true,true,false,true⟩
def slot_qtfg01 : Fin 11 → Fin (3+2) := ![0,0,0,1,1,0,1,2,1,3,4]

theorem consume_qtfg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfg01 j) (chartVal x ∘ slot_qtfg01)=0) : False := by
  have hd : digitCheck slot_qtfg01 (face mode_qtfg01 0)=true := by decide +kernel
  have hm : packedRow slot_qtfg01 (face mode_qtfg01 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qtfg01 (face mode_qtfg01 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qtfg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qtfg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 7,y 9,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfg01 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfg01 x hz

#print axioms reject_qtfg01

def mode_qtfg10 : Mode := ⟨true,true,true,false⟩
def slot_qtfg10 : Fin 11 → Fin (3+2) := ![0,0,0,1,1,0,1,1,2,3,4]

theorem consume_qtfg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfg10 j) (chartVal x ∘ slot_qtfg10)=0) : False := by
  have hd : digitCheck slot_qtfg10 (face mode_qtfg10 0)=true := by decide +kernel
  have hm : packedRow slot_qtfg10 (face mode_qtfg10 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qtfg10 (face mode_qtfg10 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qtfg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qtfg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 8,y 9,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfg10 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfg10 x hz

#print axioms reject_qtfg10

def mode_qtfg11 : Mode := ⟨true,true,true,true⟩
def slot_qtfg11 : Fin 11 → Fin (2+2) := ![0,0,0,1,1,0,1,1,1,2,3]

theorem consume_qtfg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfg11 j) (chartVal x ∘ slot_qtfg11)=0) : False := by
  have hd : digitCheck slot_qtfg11 (face mode_qtfg11 0)=true := by decide +kernel
  have hm : packedRow slot_qtfg11 (face mode_qtfg11 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qtfg11 (face mode_qtfg11 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qtfg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qtfg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 9,y 10] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfg11 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfg11 x hz

#print axioms reject_qtfg11

def mode_qtfr00 : Mode := ⟨true,true,false,false⟩
def slot_qtfr00 : Fin 11 → Fin (3+2) := ![0,0,0,1,0,0,1,2,3,4,1]

theorem consume_qtfr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfr00 j) (chartVal x ∘ slot_qtfr00)=0) : False := by
  have hd : digitCheck slot_qtfr00 (face mode_qtfr00 7)=true := by decide +kernel
  have hm : packedRow slot_qtfr00 (face mode_qtfr00 7)=[(0,24)] := by decide +kernel
  have b := packedRow_eval slot_qtfr00 (face mode_qtfr00 7) x (digitCheck_sound _ _ hd)
  rw [hm,hz 7] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (24:ℕ)) ((CharP.cast_eq_zero_iff K 31 24).mp b)

theorem reject_qtfr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtfr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 7,y 8,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfr00 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtfr00 x hz

#print axioms reject_qtfr00

def mode_qtfr01 : Mode := ⟨true,true,false,true⟩
def slot_qtfr01 : Fin 11 → Fin (2+2) := ![0,0,0,1,0,0,1,2,1,3,1]

theorem consume_qtfr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfr01 j) (chartVal x ∘ slot_qtfr01)=0) : False := by
  have hd : digitCheck slot_qtfr01 (face mode_qtfr01 6)=true := by decide +kernel
  have hm : packedRow slot_qtfr01 (face mode_qtfr01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtfr01 (face mode_qtfr01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtfr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtfr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 7,y 9] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfr01 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtfr01 x hz

#print axioms reject_qtfr01

def mode_qtfr10 : Mode := ⟨true,true,true,false⟩
def slot_qtfr10 : Fin 11 → Fin (2+2) := ![0,0,0,1,0,0,1,1,2,3,1]

theorem consume_qtfr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfr10 j) (chartVal x ∘ slot_qtfr10)=0) : False := by
  have hd : digitCheck slot_qtfr10 (face mode_qtfr10 1)=true := by decide +kernel
  have hm : packedRow slot_qtfr10 (face mode_qtfr10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtfr10 (face mode_qtfr10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtfr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtfr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 2 then (![y 8,y 9] : Fin 2 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfr10 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtfr10 x hz

#print axioms reject_qtfr10

def mode_qtfr11 : Mode := ⟨true,true,true,true⟩
def slot_qtfr11 : Fin 11 → Fin (1+2) := ![0,0,0,1,0,0,1,1,1,2,1]

theorem consume_qtfr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfr11 j) (chartVal x ∘ slot_qtfr11)=0) : False := by
  have hd : digitCheck slot_qtfr11 (face mode_qtfr11 1)=true := by decide +kernel
  have hm : packedRow slot_qtfr11 (face mode_qtfr11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qtfr11 (face mode_qtfr11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qtfr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=0) (c3 : y 3=1) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qtfr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 1 then (![y 9] : Fin 1 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfr11 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qtfr11 x hz

#print axioms reject_qtfr11

def mode_qtsb00 : Mode := ⟨true,true,false,false⟩
def slot_qtsb00 : Fin 11 → Fin (4+2) := ![0,1,0,0,2,0,1,3,4,1,5]

theorem consume_qtsb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsb00 j) (chartVal x ∘ slot_qtsb00)=0) : False := by
  have hd : digitCheck slot_qtsb00 (face mode_qtsb00 8)=true := by decide +kernel
  have hm : packedRow slot_qtsb00 (face mode_qtsb00 8)=[(0,5)] := by decide +kernel
  have b := packedRow_eval slot_qtsb00 (face mode_qtsb00 8) x (digitCheck_sound _ _ hd)
  rw [hm,hz 8] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (5:ℕ)) ((CharP.cast_eq_zero_iff K 31 5).mp b)

theorem reject_qtsb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=0) (c6 : y 6=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 4,y 7,y 8,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · exact c6
    · rfl
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsb00 x hz

#print axioms reject_qtsb00

def mode_qtsb01 : Mode := ⟨true,true,false,true⟩
def slot_qtsb01 : Fin 11 → Fin (3+2) := ![0,1,0,0,2,0,1,3,1,1,4]

theorem consume_qtsb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsb01 j) (chartVal x ∘ slot_qtsb01)=0) : False := by
  have hd : digitCheck slot_qtsb01 (face mode_qtsb01 5)=true := by decide +kernel
  have hm : packedRow slot_qtsb01 (face mode_qtsb01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qtsb01 (face mode_qtsb01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qtsb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 4,y 7,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsb01 x hz

#print axioms reject_qtsb01

def mode_qtsb10 : Mode := ⟨true,true,true,false⟩
def slot_qtsb10 : Fin 11 → Fin (3+2) := ![0,1,0,0,2,0,1,1,3,1,4]

theorem consume_qtsb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtsb10 j) (chartVal x ∘ slot_qtsb10)=0) : False := by
  have hd : digitCheck slot_qtsb10 (face mode_qtsb10 8)=true := by decide +kernel
  have hm : packedRow slot_qtsb10 (face mode_qtsb10 8)=[(0,5)] := by decide +kernel
  have b := packedRow_eval slot_qtsb10 (face mode_qtsb10 8) x (digitCheck_sound _ _ hd)
  rw [hm,hz 8] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (5:ℕ)) ((CharP.cast_eq_zero_iff K 31 5).mp b)

theorem reject_qtsb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qtsb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 4,y 8,y 10] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtsb10 := by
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
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qtsb10 x hz

#print axioms reject_qtsb10

end
end MultiplicationBudget.BReflection.Balanced
