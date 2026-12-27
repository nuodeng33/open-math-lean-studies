import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def mode_c_vs11 : Mode := ⟨true,true,true⟩
def slot_c_vs11 : Fin 10→Fin (4+2) := ![0,2,0,1,3,4,0,0,1,5]
theorem constant_c_vs11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vs11 j) (chartVal x ∘ slot_c_vs11)=0) : False := by
  have hd : digitCheck slot_c_vs11 (chartTerms mode_c_vs11 2)=true := by decide +kernel
  have hm : packedRow slot_c_vs11 (chartTerms mode_c_vs11 2)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_vs11 (chartTerms mode_c_vs11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_vs11

def mode_c_ts01 : Mode := ⟨true,false,true⟩
def slot_c_ts01 : Fin 10→Fin (5+2) := ![0,2,0,3,4,1,5,0,1,6]
theorem constant_c_ts01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_ts01 j) (chartVal x ∘ slot_c_ts01)=0) : False := by
  have hd : digitCheck slot_c_ts01 (chartTerms mode_c_ts01 5)=true := by decide +kernel
  have hm : packedRow slot_c_ts01 (chartTerms mode_c_ts01 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_ts01 (chartTerms mode_c_ts01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_ts01

def mode_c_ts11 : Mode := ⟨true,true,true⟩
def slot_c_ts11 : Fin 10→Fin (4+2) := ![0,2,0,3,4,1,0,0,1,5]
theorem constant_c_ts11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_ts11 j) (chartVal x ∘ slot_c_ts11)=0) : False := by
  have hd : digitCheck slot_c_ts11 (chartTerms mode_c_ts11 5)=true := by decide +kernel
  have hm : packedRow slot_c_ts11 (chartTerms mode_c_ts11 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_ts11 (chartTerms mode_c_ts11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_ts11

def mode_c_rs00 : Mode := ⟨true,false,false⟩
def slot_c_rs00 : Fin 10→Fin (6+2) := ![0,2,0,3,4,5,6,7,1,1]
theorem constant_c_rs00 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rs00 j) (chartVal x ∘ slot_c_rs00)=0) : False := by
  have hd : digitCheck slot_c_rs00 (chartTerms mode_c_rs00 4)=true := by decide +kernel
  have hm : packedRow slot_c_rs00 (chartTerms mode_c_rs00 4)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rs00 (chartTerms mode_c_rs00 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rs00

def mode_c_rs01 : Mode := ⟨true,false,true⟩
def slot_c_rs01 : Fin 10→Fin (5+2) := ![0,2,0,3,4,5,6,0,1,1]
theorem constant_c_rs01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rs01 j) (chartVal x ∘ slot_c_rs01)=0) : False := by
  have hd : digitCheck slot_c_rs01 (chartTerms mode_c_rs01 4)=true := by decide +kernel
  have hm : packedRow slot_c_rs01 (chartTerms mode_c_rs01 4)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rs01 (chartTerms mode_c_rs01 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rs01

def mode_c_rs10 : Mode := ⟨true,true,false⟩
def slot_c_rs10 : Fin 10→Fin (5+2) := ![0,2,0,3,4,5,0,6,1,1]
theorem constant_c_rs10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rs10 j) (chartVal x ∘ slot_c_rs10)=0) : False := by
  have hd : digitCheck slot_c_rs10 (chartTerms mode_c_rs10 4)=true := by decide +kernel
  have hm : packedRow slot_c_rs10 (chartTerms mode_c_rs10 4)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rs10 (chartTerms mode_c_rs10 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rs10

def mode_c_rs11 : Mode := ⟨true,true,true⟩
def slot_c_rs11 : Fin 10→Fin (4+2) := ![0,2,0,3,4,5,0,0,1,1]
theorem constant_c_rs11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rs11 j) (chartVal x ∘ slot_c_rs11)=0) : False := by
  have hd : digitCheck slot_c_rs11 (chartTerms mode_c_rs11 4)=true := by decide +kernel
  have hm : packedRow slot_c_rs11 (chartTerms mode_c_rs11 4)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rs11 (chartTerms mode_c_rs11 4) x (digitCheck_sound _ _ hd)
  rw [hm,hz 4] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rs11
end
end MultiplicationBudget.BReflection.Ninth
