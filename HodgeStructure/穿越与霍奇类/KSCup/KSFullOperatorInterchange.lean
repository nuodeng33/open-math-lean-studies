import KSFullOperatorSupported

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]

def swapped : Both M →ₗ[R] Both M where
  toFun := invert
  map_add' _ _ := by funext i j; exact linearTwist _ _ _ _
  map_smul' r x := by
    funext i j
    change twist i j (r • x j i) = r • twist i j (x j i)
    unfold twist
    split <;> simp

theorem swapD (f g : R × R) (x : Both M) :
    swapped (R:=R) (product f g x) = product g f (swapped (R:=R) x) := (inverted _ _ _).symm

theorem swapGrade (x : Both M) :
    swapped (R:=R) (wholeParity x) = wholeParity (swapped (R:=R) x) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapped,invert,twist,horizontal,parity,wholeParity]

def remain (u : Box M) : Both R →ₗ[R] Box M := (remove u).comp swapped

def addBack (u : Box (M →ₗ[R] R)) : Box M →ₗ[R] Both R := swapped.comp (adjoin u)

theorem remainD (f g : R × R) (u : Box M) (x : Both R) :
    remain (D g u) x = D f (remain u x) +
      parity (remain u (wholeParity (product f g x))) := by
  simp only [remain,LinearMap.comp_apply,swapGrade,swapD,removeD g f]

theorem addBackD (f g : R × R) (u : Box (M →ₗ[R] R)) (x : Box M) :
    addBack (D g u) x = product f g (addBack u x) +
      wholeParity (addBack u (parity (D f x))) := by
  simp only [addBack,LinearMap.comp_apply,adjoinD g f,map_add,swapGrade,swapD]

theorem remainTop (u : M) (x : Both R) (i : Fin 4) :
    remain (bottom u) x i = x i 0 • u := by
  rw [remain,LinearMap.comp_apply,removeTop]
  fin_cases i <;> rfl

theorem addBackTop (u : M →ₗ[R] R) (x : Box M) (i : Fin 4) :
    addBack (bottom u) x i = bottom (u (x i)) := by
  rw [addBack,LinearMap.comp_apply,adjoinTop]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [swapped,invert,twist,horizontal,bottom,act]

end
end KSOperator