import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def mode_c_rf11 : Mode := ⟨true,true,true⟩
def slot_c_rf11 : Fin 10→Fin (5+2) := ![0,2,1,3,4,5,0,0,6,1]
theorem constant_c_rf11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_rf11 j) (chartVal x ∘ slot_c_rf11)=0) : False := by
  have hd : digitCheck slot_c_rf11 (chartTerms mode_c_rf11 1)=true := by decide +kernel
  have hm : packedRow slot_c_rf11 (chartTerms mode_c_rf11 1)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_rf11 (chartTerms mode_c_rf11 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_rf11

def mode_c_s01 : Mode := ⟨false,false,true⟩
def slot_c_s01 : Fin 10→Fin (6+2) := ![0,2,0,3,4,5,6,0,1,7]
theorem constant_c_s01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_s01 j) (chartVal x ∘ slot_c_s01)=0) : False := by
  have hd : digitCheck slot_c_s01 (chartTerms mode_c_s01 5)=true := by decide +kernel
  have hm : packedRow slot_c_s01 (chartTerms mode_c_s01 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_s01 (chartTerms mode_c_s01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_s01

def mode_c_s11 : Mode := ⟨false,true,true⟩
def slot_c_s11 : Fin 10→Fin (5+2) := ![0,2,0,3,4,5,0,0,1,6]
theorem constant_c_s11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_s11 j) (chartVal x ∘ slot_c_s11)=0) : False := by
  have hd : digitCheck slot_c_s11 (chartTerms mode_c_s11 5)=true := by decide +kernel
  have hm : packedRow slot_c_s11 (chartTerms mode_c_s11 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_s11 (chartTerms mode_c_s11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_s11

def mode_c_ds01 : Mode := ⟨true,false,true⟩
def slot_c_ds01 : Fin 10→Fin (5+2) := ![0,1,0,2,3,4,5,0,1,6]
theorem constant_c_ds01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_ds01 j) (chartVal x ∘ slot_c_ds01)=0) : False := by
  have hd : digitCheck slot_c_ds01 (chartTerms mode_c_ds01 5)=true := by decide +kernel
  have hm : packedRow slot_c_ds01 (chartTerms mode_c_ds01 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_ds01 (chartTerms mode_c_ds01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_ds01

def mode_c_ds11 : Mode := ⟨true,true,true⟩
def slot_c_ds11 : Fin 10→Fin (4+2) := ![0,1,0,2,3,4,0,0,1,5]
theorem constant_c_ds11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_ds11 j) (chartVal x ∘ slot_c_ds11)=0) : False := by
  have hd : digitCheck slot_c_ds11 (chartTerms mode_c_ds11 5)=true := by decide +kernel
  have hm : packedRow slot_c_ds11 (chartTerms mode_c_ds11 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_ds11 (chartTerms mode_c_ds11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_ds11

def mode_c_xs00 : Mode := ⟨true,false,false⟩
def slot_c_xs00 : Fin 10→Fin (6+2) := ![0,2,0,3,1,4,5,6,1,7]
theorem constant_c_xs00 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xs00 j) (chartVal x ∘ slot_c_xs00)=0) : False := by
  have hd : digitCheck slot_c_xs00 (chartTerms mode_c_xs00 1)=true := by decide +kernel
  have hm : packedRow slot_c_xs00 (chartTerms mode_c_xs00 1)=[(0,12)] := by decide +kernel
  have h:=packedRow_eval slot_c_xs00 (chartTerms mode_c_xs00 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 13*h + (-5)*hp
  exact one_ne_zero ho
#print axioms constant_c_xs00

def mode_c_xs01 : Mode := ⟨true,false,true⟩
def slot_c_xs01 : Fin 10→Fin (5+2) := ![0,2,0,3,1,4,5,0,1,6]
theorem constant_c_xs01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xs01 j) (chartVal x ∘ slot_c_xs01)=0) : False := by
  have hd : digitCheck slot_c_xs01 (chartTerms mode_c_xs01 1)=true := by decide +kernel
  have hm : packedRow slot_c_xs01 (chartTerms mode_c_xs01 1)=[(0,12)] := by decide +kernel
  have h:=packedRow_eval slot_c_xs01 (chartTerms mode_c_xs01 1) x (digitCheck_sound _ _ hd)
  rw [hm,hz 1] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 13*h + (-5)*hp
  exact one_ne_zero ho
#print axioms constant_c_xs01

def mode_c_xs11 : Mode := ⟨true,true,true⟩
def slot_c_xs11 : Fin 10→Fin (4+2) := ![0,2,0,3,1,4,0,0,1,5]
theorem constant_c_xs11 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_xs11 j) (chartVal x ∘ slot_c_xs11)=0) : False := by
  have hd : digitCheck slot_c_xs11 (chartTerms mode_c_xs11 5)=true := by decide +kernel
  have hm : packedRow slot_c_xs11 (chartTerms mode_c_xs11 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_xs11 (chartTerms mode_c_xs11 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_xs11

def mode_c_vs01 : Mode := ⟨true,false,true⟩
def slot_c_vs01 : Fin 10→Fin (5+2) := ![0,2,0,1,3,4,5,0,1,6]
theorem constant_c_vs01 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vs01 j) (chartVal x ∘ slot_c_vs01)=0) : False := by
  have hd : digitCheck slot_c_vs01 (chartTerms mode_c_vs01 5)=true := by decide +kernel
  have hm : packedRow slot_c_vs01 (chartTerms mode_c_vs01 5)=[(0,7)] := by decide +kernel
  have h:=packedRow_eval slot_c_vs01 (chartTerms mode_c_vs01 5) x (digitCheck_sound _ _ hd)
  rw [hm,hz 5] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 9*h + (-2)*hp
  exact one_ne_zero ho
#print axioms constant_c_vs01

def mode_c_vs10 : Mode := ⟨true,true,false⟩
def slot_c_vs10 : Fin 10→Fin (5+2) := ![0,2,0,1,3,4,0,5,1,6]
theorem constant_c_vs10 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hz : ∀ j,evalTerms (chartTerms mode_c_vs10 j) (chartVal x ∘ slot_c_vs10)=0) : False := by
  have hd : digitCheck slot_c_vs10 (chartTerms mode_c_vs10 2)=true := by decide +kernel
  have hm : packedRow slot_c_vs10 (chartTerms mode_c_vs10 2)=[(0,19)] := by decide +kernel
  have h:=packedRow_eval slot_c_vs10 (chartTerms mode_c_vs10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at h
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at h
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ho : (1:K)=0 := by linear_combination 18*h + (-11)*hp
  exact one_ne_zero ho
#print axioms constant_c_vs10
end
end MultiplicationBudget.BReflection.Ninth
