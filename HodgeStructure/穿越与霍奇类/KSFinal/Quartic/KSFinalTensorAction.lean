import KSFinalTensorSlots

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual
variable {K : Type*} [Field K] {n : ℕ}


theorem twice_action (B D : M K) (T : ArrayT K n) :
    action B (action D T) = ∑ a, ∑ b, inSlot a B (inSlot b D T) := by
  change linearTensor B (∑ a, inSlot a D T) = _
  rw [map_sum,Finset.sum_comm]
  rfl

theorem action_commutator (B D : M K) (T : ArrayT K n) :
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

theorem stabilizer_closed (T : ArrayT ℚ n) : closed (LinearMap.ker (linearAction T)) := by
  intro a ha b hb
  have ha' : action a T = 0 := LinearMap.mem_ker.mp ha
  have hb' : action b T = 0 := LinearMap.mem_ker.mp hb
  rw [LinearMap.mem_ker]
  change action (a*b-b*a) T=0
  rw [action_commutator,ha',hb']
  change linearTensor a (0:ArrayT ℚ n) - linearTensor b (0:ArrayT ℚ n)=0
  rw [map_zero,map_zero,sub_zero]

def liftArray (T : ArrayT ℚ n) : ArrayT ℝ n := fun i => (T i:ℝ)

theorem action_cast (A : QMat) (T : ArrayT ℚ n) :
    linearAction (liftArray T) (base ℝ A) = liftArray (action A T) := by
  change action (base ℝ A) (liftArray T) = _
  funext i
  simp only [action,Finset.sum_apply,inSlot,change_apply,liftArray,Rat.cast_sum,Rat.cast_mul]
  rfl

theorem quit_rational (T : ArrayT ℚ n) (A B D E : QMat)
    (h : action (join A B D E) (liftArray T)=0) :
    action A T=0 ∧ action B T=0 ∧ action D T=0 ∧ action E T=0 := by
  change linearAction (liftArray T) (join A B D E) = 0 at h
  simp only [join,map_add,map_smul,action_cast] at h
  have hh (i) : action A T i=0 ∧ action B T i=0 ∧ action D T i=0 ∧ action E T i=0 := by
    apply independent
    have hz := congrFun h i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,liftArray] at hz
    linear_combination hz
  exact ⟨funext fun i => (hh i).1,funext fun i => (hh i).2.1,
    funext fun i => (hh i).2.2.1,funext fun i => (hh i).2.2.2⟩

end Quartic
end
end KSFinal
