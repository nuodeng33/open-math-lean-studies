import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region q after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdag11 : Mode := ⟨true,true,true,true⟩
def slot_qdag11 : Fin 11 → Fin (5+2) := ![1,0,1,2,1,3,4,1,1,5,6]

theorem consume_qdag11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdag11 j) (chartVal x ∘ slot_qdag11)=0) : False := by
  have hd : digitCheck slot_qdag11 (face mode_qdag11 2)=true := by decide +kernel
  have hm : packedRow slot_qdag11 (face mode_qdag11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdag11 (face mode_qdag11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdag11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdag11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 5,y 6,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdag11 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qdag11 x hz

#print axioms reject_qdag11

def mode_qdar01 : Mode := ⟨true,true,false,true⟩
def slot_qdar01 : Fin 11 → Fin (5+2) := ![1,0,1,2,0,3,4,5,1,6,1]

theorem consume_qdar01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdar01 j) (chartVal x ∘ slot_qdar01)=0) : False := by
  have hd : digitCheck slot_qdar01 (face mode_qdar01 6)=true := by decide +kernel
  have hm : packedRow slot_qdar01 (face mode_qdar01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdar01 (face mode_qdar01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdar01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdar01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 5,y 6,y 7,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdar01 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qdar01 x hz

#print axioms reject_qdar01

def mode_qdar11 : Mode := ⟨true,true,true,true⟩
def slot_qdar11 : Fin 11 → Fin (4+2) := ![1,0,1,2,0,3,4,1,1,5,1]

theorem consume_qdar11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdar11 j) (chartVal x ∘ slot_qdar11)=0) : False := by
  have hd : digitCheck slot_qdar11 (face mode_qdar11 6)=true := by decide +kernel
  have hm : packedRow slot_qdar11 (face mode_qdar11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdar11 (face mode_qdar11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdar11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdar11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 3,y 5,y 6,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdar11 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qdar11 x hz

#print axioms reject_qdar11

def mode_qdfb10 : Mode := ⟨true,true,true,false⟩
def slot_qdfb10 : Fin 11 → Fin (6+2) := ![0,1,1,1,2,3,4,1,5,6,7]

theorem consume_qdfb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfb10 j) (chartVal x ∘ slot_qdfb10)=0) : False := by
  have hd : digitCheck slot_qdfb10 (face mode_qdfb10 1)=true := by decide +kernel
  have hm : packedRow slot_qdfb10 (face mode_qdfb10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdfb10 (face mode_qdfb10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdfb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qdfb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 4,y 5,y 6,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfb10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfb10 x hz

#print axioms reject_qdfb10

def mode_qdfb11 : Mode := ⟨true,true,true,true⟩
def slot_qdfb11 : Fin 11 → Fin (5+2) := ![0,1,1,1,2,3,4,1,1,5,6]

theorem consume_qdfb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfb11 j) (chartVal x ∘ slot_qdfb11)=0) : False := by
  have hd : digitCheck slot_qdfb11 (face mode_qdfb11 1)=true := by decide +kernel
  have hm : packedRow slot_qdfb11 (face mode_qdfb11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdfb11 (face mode_qdfb11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdfb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdfb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 5,y 6,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfb11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfb11 x hz

#print axioms reject_qdfb11

def mode_qdfg00 : Mode := ⟨true,true,false,false⟩
def slot_qdfg00 : Fin 11 → Fin (6+2) := ![0,0,1,1,1,2,3,4,5,6,7]

theorem consume_qdfg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfg00 j) (chartVal x ∘ slot_qdfg00)=0) : False := by
  have hd : digitCheck slot_qdfg00 (face mode_qdfg00 0)=true := by decide +kernel
  have hm : packedRow slot_qdfg00 (face mode_qdfg00 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qdfg00 (face mode_qdfg00 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qdfg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=1)
    (hz : ∀ j,evalTerms (face mode_qdfg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 5,y 6,y 7,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfg00 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfg00 x hz

#print axioms reject_qdfg00

def mode_qdfg01 : Mode := ⟨true,true,false,true⟩
def slot_qdfg01 : Fin 11 → Fin (5+2) := ![0,0,1,1,1,2,3,4,1,5,6]

theorem consume_qdfg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfg01 j) (chartVal x ∘ slot_qdfg01)=0) : False := by
  have hd : digitCheck slot_qdfg01 (face mode_qdfg01 0)=true := by decide +kernel
  have hm : packedRow slot_qdfg01 (face mode_qdfg01 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qdfg01 (face mode_qdfg01 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qdfg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdfg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 5,y 6,y 7,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfg01 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfg01 x hz

#print axioms reject_qdfg01

def mode_qdfg10 : Mode := ⟨true,true,true,false⟩
def slot_qdfg10 : Fin 11 → Fin (5+2) := ![0,0,1,1,1,2,3,1,4,5,6]

theorem consume_qdfg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfg10 j) (chartVal x ∘ slot_qdfg10)=0) : False := by
  have hd : digitCheck slot_qdfg10 (face mode_qdfg10 0)=true := by decide +kernel
  have hm : packedRow slot_qdfg10 (face mode_qdfg10 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qdfg10 (face mode_qdfg10 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qdfg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qdfg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 5,y 6,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfg10 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfg10 x hz

#print axioms reject_qdfg10

def mode_qdfg11 : Mode := ⟨true,true,true,true⟩
def slot_qdfg11 : Fin 11 → Fin (4+2) := ![0,0,1,1,1,2,3,1,1,4,5]

theorem consume_qdfg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfg11 j) (chartVal x ∘ slot_qdfg11)=0) : False := by
  have hd : digitCheck slot_qdfg11 (face mode_qdfg11 0)=true := by decide +kernel
  have hm : packedRow slot_qdfg11 (face mode_qdfg11 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_qdfg11 (face mode_qdfg11 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_qdfg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdfg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 5,y 6,y 9,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfg11 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfg11 x hz

#print axioms reject_qdfg11

def mode_qdfr01 : Mode := ⟨true,true,false,true⟩
def slot_qdfr01 : Fin 11 → Fin (4+2) := ![0,0,1,1,0,2,3,4,1,5,1]

theorem consume_qdfr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfr01 j) (chartVal x ∘ slot_qdfr01)=0) : False := by
  have hd : digitCheck slot_qdfr01 (face mode_qdfr01 6)=true := by decide +kernel
  have hm : packedRow slot_qdfr01 (face mode_qdfr01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdfr01 (face mode_qdfr01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdfr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=0) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdfr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 5,y 6,y 7,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfr01 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qdfr01 x hz

#print axioms reject_qdfr01

def mode_qdfr10 : Mode := ⟨true,true,true,false⟩
def slot_qdfr10 : Fin 11 → Fin (4+2) := ![0,0,1,1,0,2,3,1,4,5,1]

theorem consume_qdfr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfr10 j) (chartVal x ∘ slot_qdfr10)=0) : False := by
  have hd : digitCheck slot_qdfr10 (face mode_qdfr10 1)=true := by decide +kernel
  have hm : packedRow slot_qdfr10 (face mode_qdfr10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdfr10 (face mode_qdfr10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdfr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=0) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdfr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 5,y 6,y 8,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfr10 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qdfr10 x hz

#print axioms reject_qdfr10

def mode_qdfr11 : Mode := ⟨true,true,true,true⟩
def slot_qdfr11 : Fin 11 → Fin (3+2) := ![0,0,1,1,0,2,3,1,1,4,1]

theorem consume_qdfr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfr11 j) (chartVal x ∘ slot_qdfr11)=0) : False := by
  have hd : digitCheck slot_qdfr11 (face mode_qdfr11 1)=true := by decide +kernel
  have hm : packedRow slot_qdfr11 (face mode_qdfr11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdfr11 (face mode_qdfr11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdfr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdfr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 5,y 6,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfr11 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qdfr11 x hz

#print axioms reject_qdfr11

def mode_qdsb01 : Mode := ⟨true,true,false,true⟩
def slot_qdsb01 : Fin 11 → Fin (5+2) := ![0,1,1,0,2,3,4,5,1,1,6]

theorem consume_qdsb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsb01 j) (chartVal x ∘ slot_qdsb01)=0) : False := by
  have hd : digitCheck slot_qdsb01 (face mode_qdsb01 5)=true := by decide +kernel
  have hm : packedRow slot_qdsb01 (face mode_qdsb01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsb01 (face mode_qdsb01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=0) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 5,y 6,y 7,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsb01 x hz

#print axioms reject_qdsb01

def mode_qdsb11 : Mode := ⟨true,true,true,true⟩
def slot_qdsb11 : Fin 11 → Fin (4+2) := ![0,1,1,0,2,3,4,1,1,1,5]

theorem consume_qdsb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsb11 j) (chartVal x ∘ slot_qdsb11)=0) : False := by
  have hd : digitCheck slot_qdsb11 (face mode_qdsb11 5)=true := by decide +kernel
  have hm : packedRow slot_qdsb11 (face mode_qdsb11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_qdsb11 (face mode_qdsb11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_qdsb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=0) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 4,y 5,y 6,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsb11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsb11 x hz

#print axioms reject_qdsb11

end
end MultiplicationBudget.BReflection.Balanced
