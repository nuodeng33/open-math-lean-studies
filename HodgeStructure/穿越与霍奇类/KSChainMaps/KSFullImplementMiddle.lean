import KSFullImplementSource

namespace KSImplement
open KSModel KSShift KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (f g : ℂ × ℂ)

theorem addMiddle (a b : Both (X →ₗ[ℂ] Y)) :
    middleMap (a+b) = middleMap a + middleMap b := by
  apply LinearMap.ext
  intro x
  rw [middleMap,restoreAdd,actionsAdd]
  rfl

theorem signMiddle (a : Both (X →ₗ[ℂ] Y)) (x : Box X) :
    -parity (middleMap a x) = middleMap (wholeParity a) (-parity x) := by
  funext i
  fin_cases i <;> simp [wholeParity,middleMap,assemble,parity,restore,
    Fin.sum_univ_four] <;> abel

def middle :
    KSModel.Tensor (one X f) (one Y g) (two (X →ₗ[ℂ] Y) f g) := by
  refine make _ _ _ middleMap addMiddle signMiddle ?_
  intro a x
  change middleMap (product f g a) x = D g (middleMap a x) -
    -parity (middleMap a (-parity (D f x)))
  rw [middleD,KSKoszul.deriv,map_neg,signMinus,neg_neg]

def middleOther :
    KSModel.Tensor (one X g) (one Y f) (two (X →ₗ[ℂ] Y) f g) := by
  let H := fun a : Both (X →ₗ[ℂ] Y) => middleMap (swapped (R:=ℂ) a)
  refine make _ _ _ H ?_ ?_ ?_
  · intro a b
    simp only [H,map_add,addMiddle]
  · intro a x
    change -parity (H a x) = H (wholeParity a) (-parity x)
    simp only [H,swapGrade,signMiddle]
  intro a x
  change H (product f g a) x = D f (H a x) - -parity (H a (-parity (D g x)))
  simp only [H,swapD,middleD,KSKoszul.deriv,map_neg,signMinus,neg_neg]

end
end KSImplement