import KSFinalLieClosure

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual
variable {K : Type*} [Field K] {n : ℕ}


/-- Coordinates of an arbitrary tensor, without a decomposability hypothesis. -/
abbrev ArrayT (K : Type*) (n : ℕ) := (Fin n → KSFull.C) → K

def inSlot (a : Fin n) (B : M K) (T : ArrayT K n) : ArrayT K n :=
  fun i => ∑ r, B (i a) r * T (Function.update i a r)

def action (B : M K) (T : ArrayT K n) := ∑ a, inSlot a B T

theorem slot_add (a : Fin n) (B D : M K) (T : ArrayT K n) :
    inSlot a (B+D) T = inSlot a B T + inSlot a D T := by
  funext i
  simp only [inSlot,Matrix.add_apply,add_mul,Finset.sum_add_distrib,Pi.add_apply]

theorem slot_scale (a : Fin n) (c : K) (B : M K) (T : ArrayT K n) :
    inSlot a (c • B) T = c • inSlot a B T := by
  funext i
  simp only [inSlot,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem slot_same (a : Fin n) (B D : M K) (T : ArrayT K n) :
    inSlot a B (inSlot a D T) = inSlot a (B*D) T := by
  funext i
  simp only [inSlot,Function.update_self,Function.update_idem,Finset.mul_sum,
    Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem slot_other (a b : Fin n) (h : a ≠ b) (B D : M K) (T : ArrayT K n) :
    inSlot a B (inSlot b D T) = inSlot b D (inSlot a B T) := by
  funext i
  simp only [inSlot,Function.update_of_ne h,Function.update_of_ne h.symm,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [Function.update_comm h,mul_left_comm]

def linearAction (T : ArrayT K n) : M K →ₗ[K] ArrayT K n where
  toFun A := action A T
  map_add' X Y := by simp only [action,slot_add,Finset.sum_add_distrib]
  map_smul' r X := by simp only [action,slot_scale,Finset.smul_sum,RingHom.id_apply]

def linearTensor (B : M K) : Module.End K (ArrayT K n) where
  toFun T := action B T
  map_add' U V := by
    funext i
    simp only [action,Finset.sum_apply,inSlot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a U := by
    funext i
    simp only [action,Finset.sum_apply,inSlot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

end Quartic
end
end KSFinal
