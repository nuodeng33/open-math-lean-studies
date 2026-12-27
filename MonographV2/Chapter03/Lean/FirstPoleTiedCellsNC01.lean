import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region n after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_nfr10 : Mode := ⟨true,false,true,false⟩
def slot_nfr10 : Fin 11 → Fin (5+2) := ![0,0,2,1,0,3,4,1,5,6,1]

theorem consume_nfr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfr10 j) (chartVal x ∘ slot_nfr10)=0) : False := by
  have hd : digitCheck slot_nfr10 (face mode_nfr10 1)=true := by decide +kernel
  have hm : packedRow slot_nfr10 (face mode_nfr10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nfr10 (face mode_nfr10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nfr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=0) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nfr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 5,y 6,y 8,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfr10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_nfr10 x hz

#print axioms reject_nfr10

def mode_nfr11 : Mode := ⟨true,false,true,true⟩
def slot_nfr11 : Fin 11 → Fin (4+2) := ![0,0,2,1,0,3,4,1,1,5,1]

theorem consume_nfr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfr11 j) (chartVal x ∘ slot_nfr11)=0) : False := by
  have hd : digitCheck slot_nfr11 (face mode_nfr11 1)=true := by decide +kernel
  have hm : packedRow slot_nfr11 (face mode_nfr11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nfr11 (face mode_nfr11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nfr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nfr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 2,y 5,y 6,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfr11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_nfr11 x hz

#print axioms reject_nfr11

def mode_nsb01 : Mode := ⟨true,false,false,true⟩
def slot_nsb01 : Fin 11 → Fin (6+2) := ![0,1,2,0,3,4,5,6,1,1,7]

theorem consume_nsb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsb01 j) (chartVal x ∘ slot_nsb01)=0) : False := by
  have hd : digitCheck slot_nsb01 (face mode_nsb01 5)=true := by decide +kernel
  have hm : packedRow slot_nsb01 (face mode_nsb01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsb01 (face mode_nsb01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=0) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 4,y 5,y 6,y 7,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsb01 x hz

#print axioms reject_nsb01

def mode_nsb11 : Mode := ⟨true,false,true,true⟩
def slot_nsb11 : Fin 11 → Fin (5+2) := ![0,1,2,0,3,4,5,1,1,1,6]

theorem consume_nsb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsb11 j) (chartVal x ∘ slot_nsb11)=0) : False := by
  have hd : digitCheck slot_nsb11 (face mode_nsb11 5)=true := by decide +kernel
  have hm : packedRow slot_nsb11 (face mode_nsb11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsb11 (face mode_nsb11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=0) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 4,y 5,y 6,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsb11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsb11 x hz

#print axioms reject_nsb11

def mode_nsg01 : Mode := ⟨true,false,false,true⟩
def slot_nsg01 : Fin 11 → Fin (5+2) := ![0,0,2,0,1,3,4,5,1,1,6]

theorem consume_nsg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsg01 j) (chartVal x ∘ slot_nsg01)=0) : False := by
  have hd : digitCheck slot_nsg01 (face mode_nsg01 5)=true := by decide +kernel
  have hm : packedRow slot_nsg01 (face mode_nsg01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsg01 (face mode_nsg01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 5,y 6,y 7,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsg01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsg01 x hz

#print axioms reject_nsg01

def mode_nsg10 : Mode := ⟨true,false,true,false⟩
def slot_nsg10 : Fin 11 → Fin (5+2) := ![0,0,2,0,1,3,4,1,5,1,6]

theorem consume_nsg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsg10 j) (chartVal x ∘ slot_nsg10)=0) : False := by
  have hd : digitCheck slot_nsg10 (face mode_nsg10 2)=true := by decide +kernel
  have hm : packedRow slot_nsg10 (face mode_nsg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nsg10 (face mode_nsg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nsg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=1) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 5,y 6,y 8,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsg10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsg10 x hz

#print axioms reject_nsg10

def mode_nsg11 : Mode := ⟨true,false,true,true⟩
def slot_nsg11 : Fin 11 → Fin (4+2) := ![0,0,2,0,1,3,4,1,1,1,5]

theorem consume_nsg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsg11 j) (chartVal x ∘ slot_nsg11)=0) : False := by
  have hd : digitCheck slot_nsg11 (face mode_nsg11 2)=true := by decide +kernel
  have hm : packedRow slot_nsg11 (face mode_nsg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nsg11 (face mode_nsg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nsg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 2,y 5,y 6,y 10] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsg11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsg11 x hz

#print axioms reject_nsg11

def mode_nsr00 : Mode := ⟨true,false,false,false⟩
def slot_nsr00 : Fin 11 → Fin (5+2) := ![0,0,2,0,0,3,4,5,6,1,1]

theorem consume_nsr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsr00 j) (chartVal x ∘ slot_nsr00)=0) : False := by
  have hd : digitCheck slot_nsr00 (face mode_nsr00 4)=true := by decide +kernel
  have hm : packedRow slot_nsr00 (face mode_nsr00 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsr00 (face mode_nsr00 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=0) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nsr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 5,y 6,y 7,y 8] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_nsr00 x hz

#print axioms reject_nsr00

def mode_nsr01 : Mode := ⟨true,false,false,true⟩
def slot_nsr01 : Fin 11 → Fin (4+2) := ![0,0,2,0,0,3,4,5,1,1,1]

theorem consume_nsr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsr01 j) (chartVal x ∘ slot_nsr01)=0) : False := by
  have hd : digitCheck slot_nsr01 (face mode_nsr01 5)=true := by decide +kernel
  have hm : packedRow slot_nsr01 (face mode_nsr01 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsr01 (face mode_nsr01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=0) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nsr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 2,y 5,y 6,y 7] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsr01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_nsr01 x hz

#print axioms reject_nsr01

def mode_nsr10 : Mode := ⟨true,false,true,false⟩
def slot_nsr10 : Fin 11 → Fin (4+2) := ![0,0,2,0,0,3,4,1,5,1,1]

theorem consume_nsr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsr10 j) (chartVal x ∘ slot_nsr10)=0) : False := by
  have hd : digitCheck slot_nsr10 (face mode_nsr10 4)=true := by decide +kernel
  have hm : packedRow slot_nsr10 (face mode_nsr10 4)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsr10 (face mode_nsr10 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=0) (c7 : y 7=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nsr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 2,y 5,y 6,y 8] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsr10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_nsr10 x hz

#print axioms reject_nsr10

def mode_nsr11 : Mode := ⟨true,false,true,true⟩
def slot_nsr11 : Fin 11 → Fin (3+2) := ![0,0,2,0,0,3,4,1,1,1,1]

theorem consume_nsr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsr11 j) (chartVal x ∘ slot_nsr11)=0) : False := by
  have hd : digitCheck slot_nsr11 (face mode_nsr11 5)=true := by decide +kernel
  have hm : packedRow slot_nsr11 (face mode_nsr11 5)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nsr11 (face mode_nsr11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nsr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c9 : y 9=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nsr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 2,y 5,y 6] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsr11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · exact c7
    · exact c8
    · exact c9
    · exact c10
  rw [he] at hz
  exact consume_nsr11 x hz

#print axioms reject_nsr11

end
end MultiplicationBudget.BReflection.Balanced
