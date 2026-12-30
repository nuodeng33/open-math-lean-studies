import KSFullImplementInsertion

namespace KSImplement
open KSModel KSShift KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (f g : ℂ × ℂ)

theorem addSource (a b : Both X) :
    sourceMap (R:=ℂ) (a+b) = sourceMap (R:=ℂ) a + sourceMap (R:=ℂ) b := by
  apply LinearMap.ext
  intro x
  simp [sourceMap,action,testRow,Fin.sum_univ_four,unwhole,uninner,restore,revertRow,
    parity,smul_add]
  abel

theorem signSource (a : Both X) (x : Both ℂ) :
    sourceMap a x = sourceMap (wholeParity a) (wholeParity x) := by
  simp [sourceMap,action,testRow,Fin.sum_univ_four,unwhole,uninner,restore,revertRow,
    parity,wholeParity]

def source :
    KSModel.Tensor (two ℂ f g) (plain X) (two X f g) := by
  refine make _ _ _ (sourceMap (R:=ℂ)) addSource signSource ?_
  intro a x
  change sourceMap (product f g a) x = 0 - sourceMap a (wholeParity (product f g x))
  rw [sourceD,zero_sub]

theorem addTarget (a b : Both (X →ₗ[ℂ] ℂ)) :
    targetMap (a+b) = targetMap a + targetMap b := rfl

theorem signTarget (a : Both (X →ₗ[ℂ] ℂ)) (x : X) :
    wholeParity (targetMap a x) = targetMap (wholeParity a) x := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [wholeParity,targetMap,parity]

def target :
    KSModel.Tensor (plain X) (two ℂ f g) (two (X →ₗ[ℂ] ℂ) f g) := by
  refine make _ _ _ targetMap addTarget signTarget ?_
  intro a x
  change targetMap (product f g a) x = product f g (targetMap a x) -
    (two ℂ f g).P (targetMap a 0)
  rw [targetD,map_zero,map_zero,sub_zero]

end
end KSImplement