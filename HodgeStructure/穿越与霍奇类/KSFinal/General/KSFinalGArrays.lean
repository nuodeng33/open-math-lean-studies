import KSFinalGFrames

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


variable {J K : Type} [Fintype J] [Field K] {n : ℕ}

/-- Coordinates of an arbitrary tensor, without a decomposability hypothesis. -/
abbrev ArrayT (J K : Type*) (n : ℕ) := (Fin n → J) → K

def inSlot (a : Fin n) (B : Matrix J J K) (T : ArrayT J K n) : ArrayT J K n :=
  fun i => ∑ r, B (i a) r * T (Function.update i a r)

def action (B : Matrix J J K) (T : ArrayT J K n) := ∑ a, inSlot a B T

theorem slot_add (a : Fin n) (B D : Matrix J J K) (T : ArrayT J K n) :
    inSlot a (B+D) T = inSlot a B T + inSlot a D T := by
  funext i
  simp only [inSlot,Matrix.add_apply,add_mul,Finset.sum_add_distrib,Pi.add_apply]

theorem slot_scale (a : Fin n) (c : K) (B : Matrix J J K) (T : ArrayT J K n) :
    inSlot a (c • B) T = c • inSlot a B T := by
  funext i
  simp only [inSlot,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem slot_same (a : Fin n) (B D : Matrix J J K) (T : ArrayT J K n) :
    inSlot a B (inSlot a D T) = inSlot a (B*D) T := by
  funext i
  simp only [inSlot,Function.update_self,Function.update_idem,Finset.mul_sum,
    Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem slot_other (a b : Fin n) (h : a ≠ b) (B D : Matrix J J K) (T : ArrayT J K n) :
    inSlot a B (inSlot b D T) = inSlot b D (inSlot a B T) := by
  funext i
  simp only [inSlot,Function.update_of_ne h,Function.update_of_ne h.symm,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [Function.update_comm h,mul_left_comm]

def linearAction (T : ArrayT J K n) : Matrix J J K →ₗ[K] ArrayT J K n where
  toFun A := action A T
  map_add' X Y := by simp only [action,slot_add,Finset.sum_add_distrib]
  map_smul' r X := by simp only [action,slot_scale,Finset.smul_sum,RingHom.id_apply]

def linearTensor (B : Matrix J J K) : Module.End K (ArrayT J K n) where
  toFun T := action B T
  map_add' U V := by
    funext i
    simp only [action,Finset.sum_apply,inSlot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a U := by
    funext i
    simp only [action,Finset.sum_apply,inSlot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _


theorem twice_action (B D : Matrix J J K) (T : ArrayT J K n) :
    action B (action D T) = ∑ a, ∑ b, inSlot a B (inSlot b D T) := by
  change linearTensor B (∑ a, inSlot a D T) = _
  rw [map_sum,Finset.sum_comm]
  rfl

theorem action_commutator (B D : Matrix J J K) (T : ArrayT J K n) :
    action (B*D-D*B) T = action B (action D T) - action D (action B T) := by
  have he : action (B*D-D*B) T = action (B*D) T - action (D*B) T :=
    map_sub (linearAction T) _ _
  rw [he,twice_action,twice_action]
  conv_rhs => rhs;rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib,action,action,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (by
    intro b _ h
    rw [slot_other a b (Ne.symm h),sub_self]),slot_same,slot_same]

theorem stabilizer_closed [DecidableEq J] (T : ArrayT J ℚ n) : closed (LinearMap.ker (linearAction T)) := by
  intro a ha b hb
  have ha' : action a T = 0 := LinearMap.mem_ker.mp ha
  have hb' : action b T = 0 := LinearMap.mem_ker.mp hb
  rw [LinearMap.mem_ker]
  change action (a*b-b*a) T=0
  rw [action_commutator,ha',hb']
  change linearTensor a (0:ArrayT J ℚ n) - linearTensor b (0:ArrayT J ℚ n)=0
  rw [map_zero,map_zero,sub_zero]

def liftArray (T : ArrayT J ℚ n) : ArrayT J ℝ n := fun i => (T i:ℝ)

theorem action_cast (A : Matrix J J ℚ) (T : ArrayT J ℚ n) :
    linearAction (liftArray T) (Shape.liftQ A) = liftArray (action A T) := by
  change action (Shape.liftQ A) (liftArray T) = _
  funext i
  simp only [action,Finset.sum_apply,inSlot,Shape.liftQ_val,liftArray,Rat.cast_sum,Rat.cast_mul]


end Standard
end
end KSFinal
