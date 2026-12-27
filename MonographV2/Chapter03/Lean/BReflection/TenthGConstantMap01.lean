import BReflection.NinthPackedChart
import BReflection.TenthGChart
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal digitCheck packedRow packedRow_eval digitCheck_sound packed_archive_zero)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def mode_c_g031 : Mode := ⟨true,true⟩
def slot_c_g031 : Fin 10→Fin (5+2) := ![1,2,3,1,4,5,0,0,6,0]
theorem constant_c_g031 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g031 j) (chartVal x ∘ slot_c_g031)=0) : False := by
  have hd : digitCheck slot_c_g031 (chartTerms mode_c_g031 4)=true := by decide +kernel
  have hm : packedRow slot_c_g031 (chartTerms mode_c_g031 4)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g031 (chartTerms mode_c_g031 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g031

def mode_c_g731 : Mode := ⟨true,true⟩
def slot_c_g731 : Fin 10→Fin (4+2) := ![0,2,1,1,3,4,0,0,5,0]
theorem constant_c_g731 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g731 j) (chartVal x ∘ slot_c_g731)=0) : False := by
  have hd : digitCheck slot_c_g731 (chartTerms mode_c_g731 4)=true := by decide +kernel
  have hm : packedRow slot_c_g731 (chartTerms mode_c_g731 4)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g731 (chartTerms mode_c_g731 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g731

def mode_c_g401 : Mode := ⟨false,true⟩
def slot_c_g401 : Fin 10→Fin (4+2) := ![0,2,0,3,4,5,0,0,1,0]
theorem constant_c_g401 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g401 j) (chartVal x ∘ slot_c_g401)=0) : False := by
  have hd : digitCheck slot_c_g401 (chartTerms mode_c_g401 3)=true := by decide +kernel
  have hm : packedRow slot_c_g401 (chartTerms mode_c_g401 3)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g401 (chartTerms mode_c_g401 3) x (digitCheck_sound _ _ hd)
  rw [hm,hz 3] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g401

def mode_c_g411 : Mode := ⟨true,true⟩
def slot_c_g411 : Fin 10→Fin (3+2) := ![0,1,0,2,3,4,0,0,1,0]
theorem constant_c_g411 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g411 j) (chartVal x ∘ slot_c_g411)=0) : False := by
  have hd : digitCheck slot_c_g411 (chartTerms mode_c_g411 3)=true := by decide +kernel
  have hm : packedRow slot_c_g411 (chartTerms mode_c_g411 3)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g411 (chartTerms mode_c_g411 3) x (digitCheck_sound _ _ hd)
  rw [hm,hz 3] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g411

def mode_c_g420 : Mode := ⟨true,false⟩
def slot_c_g420 : Fin 10→Fin (4+2) := ![0,2,0,3,1,4,0,5,1,0]
theorem constant_c_g420 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g420 j) (chartVal x ∘ slot_c_g420)=0) : False := by
  have hd : digitCheck slot_c_g420 (chartTerms mode_c_g420 0)=true := by decide +kernel
  have hm : packedRow slot_c_g420 (chartTerms mode_c_g420 0)=[(0,12)] := by decide +kernel
  have h:=packedRow_eval slot_c_g420 (chartTerms mode_c_g420 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 13*h + (-5)*hp
  exact one_ne_zero ho
#print axioms constant_c_g420

def mode_c_g421 : Mode := ⟨true,true⟩
def slot_c_g421 : Fin 10→Fin (3+2) := ![0,2,0,3,1,4,0,0,1,0]
theorem constant_c_g421 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g421 j) (chartVal x ∘ slot_c_g421)=0) : False := by
  have hd : digitCheck slot_c_g421 (chartTerms mode_c_g421 0)=true := by decide +kernel
  have hm : packedRow slot_c_g421 (chartTerms mode_c_g421 0)=[(0,12)] := by decide +kernel
  have h:=packedRow_eval slot_c_g421 (chartTerms mode_c_g421 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 13*h + (-5)*hp
  exact one_ne_zero ho
#print axioms constant_c_g421

def mode_c_g430 : Mode := ⟨true,false⟩
def slot_c_g430 : Fin 10→Fin (4+2) := ![0,2,0,1,3,4,0,5,1,0]
theorem constant_c_g430 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g430 j) (chartVal x ∘ slot_c_g430)=0) : False := by
  have hd : digitCheck slot_c_g430 (chartTerms mode_c_g430 2)=true := by decide +kernel
  have hm : packedRow slot_c_g430 (chartTerms mode_c_g430 2)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g430 (chartTerms mode_c_g430 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g430

def mode_c_g431 : Mode := ⟨true,true⟩
def slot_c_g431 : Fin 10→Fin (3+2) := ![0,2,0,1,3,4,0,0,1,0]
theorem constant_c_g431 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g431 j) (chartVal x ∘ slot_c_g431)=0) : False := by
  have hd : digitCheck slot_c_g431 (chartTerms mode_c_g431 2)=true := by decide +kernel
  have hm : packedRow slot_c_g431 (chartTerms mode_c_g431 2)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g431 (chartTerms mode_c_g431 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g431

def mode_c_g451 : Mode := ⟨true,true⟩
def slot_c_g451 : Fin 10→Fin (3+2) := ![0,2,0,3,4,1,0,0,1,0]
theorem constant_c_g451 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_g451 j) (chartVal x ∘ slot_c_g451)=0) : False := by
  have hd : digitCheck slot_c_g451 (chartTerms mode_c_g451 3)=true := by decide +kernel
  have hm : packedRow slot_c_g451 (chartTerms mode_c_g451 3)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_g451 (chartTerms mode_c_g451 3) x (digitCheck_sound _ _ hd)
  rw [hm,hz 3] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_g451
end
end MultiplicationBudget.BReflection.TenthG
