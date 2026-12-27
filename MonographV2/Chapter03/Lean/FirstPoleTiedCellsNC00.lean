import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer

/-! Nonzero constant rows in region n after the forced coordinate specializations. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_nag10 : Mode := ⟨true,false,true,false⟩
def slot_nag10 : Fin 11 → Fin (7+2) := ![1,0,2,3,1,4,5,1,6,7,8]

theorem consume_nag10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nag10 j) (chartVal x ∘ slot_nag10)=0) : False := by
  have hd : digitCheck slot_nag10 (face mode_nag10 2)=true := by decide +kernel
  have hm : packedRow slot_nag10 (face mode_nag10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nag10 (face mode_nag10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nag10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c4 : y 4=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_nag10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 3,y 5,y 6,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nag10 := by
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
  exact consume_nag10 x hz

#print axioms reject_nag10

def mode_nag11 : Mode := ⟨true,false,true,true⟩
def slot_nag11 : Fin 11 → Fin (6+2) := ![1,0,2,3,1,4,5,1,1,6,7]

theorem consume_nag11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nag11 j) (chartVal x ∘ slot_nag11)=0) : False := by
  have hd : digitCheck slot_nag11 (face mode_nag11 2)=true := by decide +kernel
  have hm : packedRow slot_nag11 (face mode_nag11 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nag11 (face mode_nag11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nag11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nag11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 3,y 5,y 6,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nag11 := by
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
  exact consume_nag11 x hz

#print axioms reject_nag11

def mode_nar01 : Mode := ⟨true,false,false,true⟩
def slot_nar01 : Fin 11 → Fin (6+2) := ![1,0,2,3,0,4,5,6,1,7,1]

theorem consume_nar01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nar01 j) (chartVal x ∘ slot_nar01)=0) : False := by
  have hd : digitCheck slot_nar01 (face mode_nar01 6)=true := by decide +kernel
  have hm : packedRow slot_nar01 (face mode_nar01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nar01 (face mode_nar01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nar01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c4 : y 4=0) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nar01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 3,y 5,y 6,y 7,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nar01 := by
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
  exact consume_nar01 x hz

#print axioms reject_nar01

def mode_nar11 : Mode := ⟨true,false,true,true⟩
def slot_nar11 : Fin 11 → Fin (5+2) := ![1,0,2,3,0,4,5,1,1,6,1]

theorem consume_nar11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nar11 j) (chartVal x ∘ slot_nar11)=0) : False := by
  have hd : digitCheck slot_nar11 (face mode_nar11 6)=true := by decide +kernel
  have hm : packedRow slot_nar11 (face mode_nar11 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nar11 (face mode_nar11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nar11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c4 : y 4=0) (c7 : y 7=1) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nar11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 3,y 5,y 6,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nar11 := by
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
  exact consume_nar11 x hz

#print axioms reject_nar11

def mode_nfb10 : Mode := ⟨true,false,true,false⟩
def slot_nfb10 : Fin 11 → Fin (7+2) := ![0,1,2,1,3,4,5,1,6,7,8]

theorem consume_nfb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfb10 j) (chartVal x ∘ slot_nfb10)=0) : False := by
  have hd : digitCheck slot_nfb10 (face mode_nfb10 1)=true := by decide +kernel
  have hm : packedRow slot_nfb10 (face mode_nfb10 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nfb10 (face mode_nfb10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nfb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_nfb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 4,y 5,y 6,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfb10 := by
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
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nfb10 x hz

#print axioms reject_nfb10

def mode_nfb11 : Mode := ⟨true,false,true,true⟩
def slot_nfb11 : Fin 11 → Fin (6+2) := ![0,1,2,1,3,4,5,1,1,6,7]

theorem consume_nfb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfb11 j) (chartVal x ∘ slot_nfb11)=0) : False := by
  have hd : digitCheck slot_nfb11 (face mode_nfb11 1)=true := by decide +kernel
  have hm : packedRow slot_nfb11 (face mode_nfb11 1)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_nfb11 (face mode_nfb11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_nfb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nfb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 4,y 5,y 6,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfb11 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nfb11 x hz

#print axioms reject_nfb11

def mode_nfg00 : Mode := ⟨true,false,false,false⟩
def slot_nfg00 : Fin 11 → Fin (7+2) := ![0,0,2,1,1,3,4,5,6,7,8]

theorem consume_nfg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfg00 j) (chartVal x ∘ slot_nfg00)=0) : False := by
  have hd : digitCheck slot_nfg00 (face mode_nfg00 0)=true := by decide +kernel
  have hm : packedRow slot_nfg00 (face mode_nfg00 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_nfg00 (face mode_nfg00 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_nfg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=1)
    (hz : ∀ j,evalTerms (face mode_nfg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfg00 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nfg00 x hz

#print axioms reject_nfg00

def mode_nfg01 : Mode := ⟨true,false,false,true⟩
def slot_nfg01 : Fin 11 → Fin (6+2) := ![0,0,2,1,1,3,4,5,1,6,7]

theorem consume_nfg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfg01 j) (chartVal x ∘ slot_nfg01)=0) : False := by
  have hd : digitCheck slot_nfg01 (face mode_nfg01 0)=true := by decide +kernel
  have hm : packedRow slot_nfg01 (face mode_nfg01 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_nfg01 (face mode_nfg01 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_nfg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nfg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 5,y 6,y 7,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfg01 := by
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
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nfg01 x hz

#print axioms reject_nfg01

def mode_nfg10 : Mode := ⟨true,false,true,false⟩
def slot_nfg10 : Fin 11 → Fin (6+2) := ![0,0,2,1,1,3,4,1,5,6,7]

theorem consume_nfg10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfg10 j) (chartVal x ∘ slot_nfg10)=0) : False := by
  have hd : digitCheck slot_nfg10 (face mode_nfg10 0)=true := by decide +kernel
  have hm : packedRow slot_nfg10 (face mode_nfg10 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_nfg10 (face mode_nfg10 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_nfg10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_nfg10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 5,y 6,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfg10 := by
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
    · rfl
  rw [he] at hz
  exact consume_nfg10 x hz

#print axioms reject_nfg10

def mode_nfg11 : Mode := ⟨true,false,true,true⟩
def slot_nfg11 : Fin 11 → Fin (5+2) := ![0,0,2,1,1,3,4,1,1,5,6]

theorem consume_nfg11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfg11 j) (chartVal x ∘ slot_nfg11)=0) : False := by
  have hd : digitCheck slot_nfg11 (face mode_nfg11 0)=true := by decide +kernel
  have hm : packedRow slot_nfg11 (face mode_nfg11 0)=[(0,23)] := by decide +kernel
  have b := packedRow_eval slot_nfg11 (face mode_nfg11 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (23:ℕ)) ((CharP.cast_eq_zero_iff K 31 23).mp b)

theorem reject_nfg11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nfg11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 5,y 6,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfg11 := by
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
    · rfl
  rw [he] at hz
  exact consume_nfg11 x hz

#print axioms reject_nfg11

def mode_nfr01 : Mode := ⟨true,false,false,true⟩
def slot_nfr01 : Fin 11 → Fin (5+2) := ![0,0,2,1,0,3,4,5,1,6,1]

theorem consume_nfr01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfr01 j) (chartVal x ∘ slot_nfr01)=0) : False := by
  have hd : digitCheck slot_nfr01 (face mode_nfr01 6)=true := by decide +kernel
  have hm : packedRow slot_nfr01 (face mode_nfr01 6)=[(0,7)] := by decide +kernel
  have b := packedRow_eval slot_nfr01 (face mode_nfr01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (7:ℕ)) ((CharP.cast_eq_zero_iff K 31 7).mp b)

theorem reject_nfr01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=0) (c8 : y 8=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nfr01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 2,y 5,y 6,y 7,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfr01 := by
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
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_nfr01 x hz

#print axioms reject_nfr01

end
end MultiplicationBudget.BReflection.Balanced
