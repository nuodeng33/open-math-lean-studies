import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region p after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_ptr01 : Mode := ⟨false,true,false,true⟩
def slot_ptr01 : Fin 11 → Fin (4+2) := ![2,0,0,3,0,0,1,4,1,5,1]

theorem consume_ptr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptr01 j) (chartVal x ∘ slot_ptr01)=0) : False := by
  have hd : digitCheck slot_ptr01 (face mode_ptr01 6)=true := by decide +kernel
  have hm : packedRow slot_ptr01 (face mode_ptr01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_ptr01 (face mode_ptr01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_ptr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_ptr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 0,y 3,y 7,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptr01 := by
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
    · exact c10
  rw [he] at hz
  exact consume_ptr01 x hz

#print axioms reject_ptr01

def mode_ptr10 : Mode := ⟨false,true,true,false⟩
def slot_ptr10 : Fin 11 → Fin (4+2) := ![2,0,0,3,0,0,1,1,4,5,1]

theorem consume_ptr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptr10 j) (chartVal x ∘ slot_ptr10)=0) : False := by
  have hd : digitCheck slot_ptr10 (face mode_ptr10 9)=true := by decide +kernel
  have hm : packedRow slot_ptr10 (face mode_ptr10 9)=[(0,5)] := by decide +kernel
  have b := packedRow_eval slot_ptr10 (face mode_ptr10 9) x (digitCheck_sound _ _ hd)
  rw [hm,hz 9] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (5:ℕ)) ((CharP.cast_eq_zero_iff K 31 5).mp b)

theorem reject_ptr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_ptr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 0,y 3,y 8,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptr10 := by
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
    · exact c10
  rw [he] at hz
  exact consume_ptr10 x hz

#print axioms reject_ptr10

def mode_ptr11 : Mode := ⟨false,true,true,true⟩
def slot_ptr11 : Fin 11 → Fin (3+2) := ![2,0,0,3,0,0,1,1,1,4,1]

theorem consume_ptr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptr11 j) (chartVal x ∘ slot_ptr11)=0) : False := by
  have hd : digitCheck slot_ptr11 (face mode_ptr11 6)=true := by decide +kernel
  have hm : packedRow slot_ptr11 (face mode_ptr11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_ptr11 (face mode_ptr11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_ptr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_ptr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 3 then (![y 0,y 3,y 9] : Fin 3 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptr11 := by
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
    · exact c10
  rw [he] at hz
  exact consume_ptr11 x hz

#print axioms reject_ptr11

def mode_pxg10 : Mode := ⟨false,true,true,false⟩
def slot_pxg10 : Fin 11 → Fin (6+2) := ![2,0,0,3,1,1,4,1,5,6,7]

theorem consume_pxg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxg10 j) (chartVal x ∘ slot_pxg10)=0) : False := by
  have hd : digitCheck slot_pxg10 (face mode_pxg10 2)=true := by decide +kernel
  have hm : packedRow slot_pxg10 (face mode_pxg10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_pxg10 (face mode_pxg10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_pxg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_pxg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 6,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxg10 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pxg10 x hz

#print axioms reject_pxg10

def mode_pxg11 : Mode := ⟨false,true,true,true⟩
def slot_pxg11 : Fin 11 → Fin (5+2) := ![2,0,0,3,1,1,4,1,1,5,6]

theorem consume_pxg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxg11 j) (chartVal x ∘ slot_pxg11)=0) : False := by
  have hd : digitCheck slot_pxg11 (face mode_pxg11 2)=true := by decide +kernel
  have hm : packedRow slot_pxg11 (face mode_pxg11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_pxg11 (face mode_pxg11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_pxg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pxg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 6,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxg11 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pxg11 x hz

#print axioms reject_pxg11

def mode_pxr00 : Mode := ⟨false,true,false,false⟩
def slot_pxr00 : Fin 11 → Fin (6+2) := ![2,0,0,3,0,1,4,5,6,7,1]

theorem consume_pxr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxr00 j) (chartVal x ∘ slot_pxr00)=0) : False := by
  have hd : digitCheck slot_pxr00 (face mode_pxr00 2)=true := by decide +kernel
  have hm : packedRow slot_pxr00 (face mode_pxr00 2)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_pxr00 (face mode_pxr00 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_pxr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pxr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 6,y 7,y 8,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxr00 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pxr00 x hz

#print axioms reject_pxr00

def mode_pxr01 : Mode := ⟨false,true,false,true⟩
def slot_pxr01 : Fin 11 → Fin (5+2) := ![2,0,0,3,0,1,4,5,1,6,1]

theorem consume_pxr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxr01 j) (chartVal x ∘ slot_pxr01)=0) : False := by
  have hd : digitCheck slot_pxr01 (face mode_pxr01 2)=true := by decide +kernel
  have hm : packedRow slot_pxr01 (face mode_pxr01 2)=[(0,12)] := by decide +kernel
  have b := packedRow_eval slot_pxr01 (face mode_pxr01 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (12:ℕ)) ((CharP.cast_eq_zero_iff K 31 12).mp b)

theorem reject_pxr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pxr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 6,y 7,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxr01 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pxr01 x hz

#print axioms reject_pxr01

def mode_pxr11 : Mode := ⟨false,true,true,true⟩
def slot_pxr11 : Fin 11 → Fin (4+2) := ![2,0,0,3,0,1,4,1,1,5,1]

theorem consume_pxr11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxr11 j) (chartVal x ∘ slot_pxr11)=0) : False := by
  have hd : digitCheck slot_pxr11 (face mode_pxr11 6)=true := by decide +kernel
  have hm : packedRow slot_pxr11 (face mode_pxr11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_pxr11 (face mode_pxr11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_pxr11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pxr11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 4 then (![y 0,y 3,y 6,y 9] : Fin 4 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxr11 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pxr11 x hz

#print axioms reject_pxr11

end
end MultiplicationBudget.BReflection.Balanced
