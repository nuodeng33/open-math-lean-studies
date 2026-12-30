import KSFullImplementConstruction

namespace KSImplement
open KSModel KSShift KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (f g : ℂ × ℂ)

theorem addRemove (a b : Box X) :
    remove (R:=ℂ) (a+b) = remove (R:=ℂ) a + remove (R:=ℂ) b := by
  apply LinearMap.ext
  intro x
  funext i
  simp [remove,testRow,Fin.sum_univ_four,revertRow,parity,smul_add]
  abel

theorem minusRemove (a : Box X) (x : Both ℂ) :
    -parity (remove a x) = remove (-parity a) (wholeParity x) := by
  funext j
  fin_cases j <;> simp [remove,testRow,Fin.sum_univ_four,revertRow,parity,wholeParity]
    <;> abel

def removeFirst :
    KSModel.Tensor (two ℂ f g) (one X g) (one X f) := by
  refine make _ _ _ remove addRemove minusRemove ?_
  intro a x
  change remove (D f a) x = D g (remove a x) - -parity (remove a (wholeParity (product f g x)))
  rw [sub_neg_eq_add,removeD]

def removeSecond :
    KSModel.Tensor (two ℂ f g) (one X f) (one X g) := by
  refine make _ _ _ remain ?_ ?_ ?_
  · intro a b
    rw [remain,remain,remain,addRemove,LinearMap.add_comp]
  · intro a x
    change -parity (remain a x) = remain (-parity a) (wholeParity x)
    rw [remain,remain,LinearMap.comp_apply,LinearMap.comp_apply,swapGrade,minusRemove]
  intro a x
  change remain (D g a) x = D f (remain a x) - -parity (remain a (wholeParity (product f g x)))
  rw [sub_neg_eq_add,remainD]

end
end KSImplement