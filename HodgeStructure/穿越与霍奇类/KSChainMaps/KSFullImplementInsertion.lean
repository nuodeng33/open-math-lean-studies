import KSFullImplementRemoval

namespace KSImplement
open KSModel KSShift KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (f g : ℂ × ℂ)

theorem addAdjoin (a b : Box (X →ₗ[ℂ] ℂ)) :
    adjoin (a+b) = adjoin a + adjoin b := by
  apply LinearMap.ext
  intro x
  funext i j
  simp [adjoin,parityAdd]

theorem signAdjoin (a : Box (X →ₗ[ℂ] ℂ)) (x : Box X) :
    wholeParity (adjoin a x) = adjoin (-parity a) (-parity x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [wholeParity,adjoin,parity]

omit [Module ℂ X] in
theorem gradeNeg (x : Both X) : wholeParity (-x) = -wholeParity x := by
  funext i
  fin_cases i <;> simp [wholeParity,signMinus]

def insertFirst :
    KSModel.Tensor (one X g) (two ℂ f g) (one (X →ₗ[ℂ] ℂ) f) := by
  refine make _ _ _ adjoin addAdjoin signAdjoin ?_
  intro a x
  change adjoin (D f a) x = product f g (adjoin a x) -
    wholeParity (adjoin a (-parity (D g x)))
  rw [map_neg,gradeNeg,sub_neg_eq_add,adjoinD]

def insertSecond :
    KSModel.Tensor (one X f) (two ℂ f g) (one (X →ₗ[ℂ] ℂ) g) := by
  refine make _ _ _ addBack ?_ ?_ ?_
  · intro a b
    rw [addBack,addBack,addBack,addAdjoin,LinearMap.comp_add]
  · intro a x
    change wholeParity (addBack a x) = addBack (-parity a) (-parity x)
    rw [addBack,addBack,LinearMap.comp_apply,LinearMap.comp_apply,←swapGrade,signAdjoin]
  intro a x
  change addBack (D g a) x = product f g (addBack a x) -
    wholeParity (addBack a (-parity (D f x)))
  rw [map_neg,gradeNeg,sub_neg_eq_add,addBackD]

end
end KSImplement