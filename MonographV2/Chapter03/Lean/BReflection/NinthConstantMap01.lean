import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def mode_c_xh01 : Mode := ⟨true,false,true⟩
def slot_c_xh01 : Fin 10→Fin (7+2) := ![1,2,3,4,1,5,6,0,7,8]
theorem constant_c_xh01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xh01 j) (chartVal x ∘ slot_c_xh01)=0) : False := by
  have hd : digitCheck slot_c_xh01 (chartTerms mode_c_xh01 7)=true := by decide +kernel
  have hm : packedRow slot_c_xh01 (chartTerms mode_c_xh01 7)=[(0,23)] := by decide +kernel
  have h:=packedRow_eval slot_c_xh01 (chartTerms mode_c_xh01 7) x (digitCheck_sound _ _ hd)
  rw [hm,hz 7] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 27*h + (-20)*hp
  exact one_ne_zero ho
#print axioms constant_c_xh01

def mode_c_xh11 : Mode := ⟨true,true,true⟩
def slot_c_xh11 : Fin 10→Fin (6+2) := ![1,2,3,4,1,5,0,0,6,7]
theorem constant_c_xh11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xh11 j) (chartVal x ∘ slot_c_xh11)=0) : False := by
  have hd : digitCheck slot_c_xh11 (chartTerms mode_c_xh11 7)=true := by decide +kernel
  have hm : packedRow slot_c_xh11 (chartTerms mode_c_xh11 7)=[(0,23)] := by decide +kernel
  have h:=packedRow_eval slot_c_xh11 (chartTerms mode_c_xh11 7) x (digitCheck_sound _ _ hd)
  rw [hm,hz 7] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 27*h + (-20)*hp
  exact one_ne_zero ho
#print axioms constant_c_xh11

def mode_c_vh10 : Mode := ⟨true,true,false⟩
def slot_c_vh10 : Fin 10→Fin (7+2) := ![1,2,3,1,4,5,0,6,7,8]
theorem constant_c_vh10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vh10 j) (chartVal x ∘ slot_c_vh10)=0) : False := by
  have hd : digitCheck slot_c_vh10 (chartTerms mode_c_vh10 2)=true := by decide +kernel
  have hm : packedRow slot_c_vh10 (chartTerms mode_c_vh10 2)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_vh10 (chartTerms mode_c_vh10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_vh10

def mode_c_vh11 : Mode := ⟨true,true,true⟩
def slot_c_vh11 : Fin 10→Fin (6+2) := ![1,2,3,1,4,5,0,0,6,7]
theorem constant_c_vh11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vh11 j) (chartVal x ∘ slot_c_vh11)=0) : False := by
  have hd : digitCheck slot_c_vh11 (chartTerms mode_c_vh11 2)=true := by decide +kernel
  have hm : packedRow slot_c_vh11 (chartTerms mode_c_vh11 2)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_vh11 (chartTerms mode_c_vh11 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_vh11

def mode_c_rh01 : Mode := ⟨true,false,true⟩
def slot_c_rh01 : Fin 10→Fin (7+2) := ![1,2,3,4,5,6,7,0,8,1]
theorem constant_c_rh01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rh01 j) (chartVal x ∘ slot_c_rh01)=0) : False := by
  have hd : digitCheck slot_c_rh01 (chartTerms mode_c_rh01 6)=true := by decide +kernel
  have hm : packedRow slot_c_rh01 (chartTerms mode_c_rh01 6)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rh01 (chartTerms mode_c_rh01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rh01

def mode_c_rh11 : Mode := ⟨true,true,true⟩
def slot_c_rh11 : Fin 10→Fin (6+2) := ![1,2,3,4,5,6,0,0,7,1]
theorem constant_c_rh11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rh11 j) (chartVal x ∘ slot_c_rh11)=0) : False := by
  have hd : digitCheck slot_c_rh11 (chartTerms mode_c_rh11 6)=true := by decide +kernel
  have hm : packedRow slot_c_rh11 (chartTerms mode_c_rh11 6)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rh11 (chartTerms mode_c_rh11 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rh11

def mode_c_f10 : Mode := ⟨false,true,false⟩
def slot_c_f10 : Fin 10→Fin (7+2) := ![0,2,1,3,4,5,0,6,7,8]
theorem constant_c_f10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_f10 j) (chartVal x ∘ slot_c_f10)=0) : False := by
  have hd : digitCheck slot_c_f10 (chartTerms mode_c_f10 1)=true := by decide +kernel
  have hm : packedRow slot_c_f10 (chartTerms mode_c_f10 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_f10 (chartTerms mode_c_f10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_f10

def mode_c_f11 : Mode := ⟨false,true,true⟩
def slot_c_f11 : Fin 10→Fin (6+2) := ![0,2,1,3,4,5,0,0,6,7]
theorem constant_c_f11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_f11 j) (chartVal x ∘ slot_c_f11)=0) : False := by
  have hd : digitCheck slot_c_f11 (chartTerms mode_c_f11 1)=true := by decide +kernel
  have hm : packedRow slot_c_f11 (chartTerms mode_c_f11 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_f11 (chartTerms mode_c_f11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_f11

def mode_c_df10 : Mode := ⟨true,true,false⟩
def slot_c_df10 : Fin 10→Fin (6+2) := ![0,1,1,2,3,4,0,5,6,7]
theorem constant_c_df10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_df10 j) (chartVal x ∘ slot_c_df10)=0) : False := by
  have hd : digitCheck slot_c_df10 (chartTerms mode_c_df10 1)=true := by decide +kernel
  have hm : packedRow slot_c_df10 (chartTerms mode_c_df10 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_df10 (chartTerms mode_c_df10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_df10

def mode_c_df11 : Mode := ⟨true,true,true⟩
def slot_c_df11 : Fin 10→Fin (5+2) := ![0,1,1,2,3,4,0,0,5,6]
theorem constant_c_df11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_df11 j) (chartVal x ∘ slot_c_df11)=0) : False := by
  have hd : digitCheck slot_c_df11 (chartTerms mode_c_df11 1)=true := by decide +kernel
  have hm : packedRow slot_c_df11 (chartTerms mode_c_df11 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_df11 (chartTerms mode_c_df11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_df11
end
end MultiplicationBudget.BReflection.Ninth
