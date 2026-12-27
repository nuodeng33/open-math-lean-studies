import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def mode_c_xf10 : Mode := ⟨true,true,false⟩
def slot_c_xf10 : Fin 10→Fin (6+2) := ![0,2,1,3,1,4,0,5,6,7]
theorem constant_c_xf10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xf10 j) (chartVal x ∘ slot_c_xf10)=0) : False := by
  have hd : digitCheck slot_c_xf10 (chartTerms mode_c_xf10 1)=true := by decide +kernel
  have hm : packedRow slot_c_xf10 (chartTerms mode_c_xf10 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_xf10 (chartTerms mode_c_xf10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_xf10

def mode_c_xf11 : Mode := ⟨true,true,true⟩
def slot_c_xf11 : Fin 10→Fin (5+2) := ![0,2,1,3,1,4,0,0,5,6]
theorem constant_c_xf11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xf11 j) (chartVal x ∘ slot_c_xf11)=0) : False := by
  have hd : digitCheck slot_c_xf11 (chartTerms mode_c_xf11 1)=true := by decide +kernel
  have hm : packedRow slot_c_xf11 (chartTerms mode_c_xf11 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_xf11 (chartTerms mode_c_xf11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_xf11

def mode_c_vf00 : Mode := ⟨true,false,false⟩
def slot_c_vf00 : Fin 10→Fin (7+2) := ![0,2,1,1,3,4,5,6,7,8]
theorem constant_c_vf00 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vf00 j) (chartVal x ∘ slot_c_vf00)=0) : False := by
  have hd : digitCheck slot_c_vf00 (chartTerms mode_c_vf00 0)=true := by decide +kernel
  have hm : packedRow slot_c_vf00 (chartTerms mode_c_vf00 0)=[(0,23)] := by decide +kernel
  have h:=packedRow_eval slot_c_vf00 (chartTerms mode_c_vf00 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 27*h + (-20)*hp
  exact one_ne_zero ho
#print axioms constant_c_vf00

def mode_c_vf01 : Mode := ⟨true,false,true⟩
def slot_c_vf01 : Fin 10→Fin (6+2) := ![0,2,1,1,3,4,5,0,6,7]
theorem constant_c_vf01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vf01 j) (chartVal x ∘ slot_c_vf01)=0) : False := by
  have hd : digitCheck slot_c_vf01 (chartTerms mode_c_vf01 0)=true := by decide +kernel
  have hm : packedRow slot_c_vf01 (chartTerms mode_c_vf01 0)=[(0,23)] := by decide +kernel
  have h:=packedRow_eval slot_c_vf01 (chartTerms mode_c_vf01 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 27*h + (-20)*hp
  exact one_ne_zero ho
#print axioms constant_c_vf01

def mode_c_vf10 : Mode := ⟨true,true,false⟩
def slot_c_vf10 : Fin 10→Fin (6+2) := ![0,2,1,1,3,4,0,5,6,7]
theorem constant_c_vf10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vf10 j) (chartVal x ∘ slot_c_vf10)=0) : False := by
  have hd : digitCheck slot_c_vf10 (chartTerms mode_c_vf10 0)=true := by decide +kernel
  have hm : packedRow slot_c_vf10 (chartTerms mode_c_vf10 0)=[(0,23)] := by decide +kernel
  have h:=packedRow_eval slot_c_vf10 (chartTerms mode_c_vf10 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 27*h + (-20)*hp
  exact one_ne_zero ho
#print axioms constant_c_vf10

def mode_c_vf11 : Mode := ⟨true,true,true⟩
def slot_c_vf11 : Fin 10→Fin (5+2) := ![0,2,1,1,3,4,0,0,5,6]
theorem constant_c_vf11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vf11 j) (chartVal x ∘ slot_c_vf11)=0) : False := by
  have hd : digitCheck slot_c_vf11 (chartTerms mode_c_vf11 0)=true := by decide +kernel
  have hm : packedRow slot_c_vf11 (chartTerms mode_c_vf11 0)=[(0,23)] := by decide +kernel
  have h:=packedRow_eval slot_c_vf11 (chartTerms mode_c_vf11 0) x (digitCheck_sound _ _ hd)
  rw [hm,hz 0] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 27*h + (-20)*hp
  exact one_ne_zero ho
#print axioms constant_c_vf11

def mode_c_tf10 : Mode := ⟨true,true,false⟩
def slot_c_tf10 : Fin 10→Fin (6+2) := ![0,2,1,3,4,1,0,5,6,7]
theorem constant_c_tf10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_tf10 j) (chartVal x ∘ slot_c_tf10)=0) : False := by
  have hd : digitCheck slot_c_tf10 (chartTerms mode_c_tf10 1)=true := by decide +kernel
  have hm : packedRow slot_c_tf10 (chartTerms mode_c_tf10 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_tf10 (chartTerms mode_c_tf10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_tf10

def mode_c_tf11 : Mode := ⟨true,true,true⟩
def slot_c_tf11 : Fin 10→Fin (5+2) := ![0,2,1,3,4,1,0,0,5,6]
theorem constant_c_tf11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_tf11 j) (chartVal x ∘ slot_c_tf11)=0) : False := by
  have hd : digitCheck slot_c_tf11 (chartTerms mode_c_tf11 1)=true := by decide +kernel
  have hm : packedRow slot_c_tf11 (chartTerms mode_c_tf11 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_tf11 (chartTerms mode_c_tf11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_tf11

def mode_c_rf01 : Mode := ⟨true,false,true⟩
def slot_c_rf01 : Fin 10→Fin (6+2) := ![0,2,1,3,4,5,6,0,7,1]
theorem constant_c_rf01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rf01 j) (chartVal x ∘ slot_c_rf01)=0) : False := by
  have hd : digitCheck slot_c_rf01 (chartTerms mode_c_rf01 6)=true := by decide +kernel
  have hm : packedRow slot_c_rf01 (chartTerms mode_c_rf01 6)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_rf01 (chartTerms mode_c_rf01 6) x (digitCheck_sound _ _ hd)
  rw [hm,hz 6] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_rf01

def mode_c_rf10 : Mode := ⟨true,true,false⟩
def slot_c_rf10 : Fin 10→Fin (6+2) := ![0,2,1,3,4,5,0,6,7,1]
theorem constant_c_rf10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rf10 j) (chartVal x ∘ slot_c_rf10)=0) : False := by
  have hd : digitCheck slot_c_rf10 (chartTerms mode_c_rf10 1)=true := by decide +kernel
  have hm : packedRow slot_c_rf10 (chartTerms mode_c_rf10 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_rf10 (chartTerms mode_c_rf10 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_rf10
end
end MultiplicationBudget.BReflection.Ninth
