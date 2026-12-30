import KSFullModelDetection

namespace KSShift
open KSUnary KSBar KSModel KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDg (neg)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

def plain (X : Type) [AddCommGroup X] : KSBar.Complex X where
  d := 0
  P := AddMonoidHom.id _
  zero _ := rfl
  grade _ := rfl
  odd _ := (neg_zero).symm

def one (X : Type) [AddCommGroup X] [Module ℂ X] (f : ℂ × ℂ) : KSBar.Complex (Box X) where
  d := ⟨⟨D f,Dzero _⟩,plusD _⟩
  P := {
    toFun x := -parity x
    map_zero' := by funext i; fin_cases i <;> simp [parity]
    map_add' x y := by rw [parityAdd,neg_add] }
  zero := differential f
  grade x := by
    change -parity (-parity x) = x
    rw [signMinus,parity2,neg_neg]
  odd x := by
    change -parity (D f x) = -D f (-parity x)
    rw [parityD,Dneg]

theorem prodZero (f g : ℂ × ℂ) : product f g (0:Both X) = 0 := by
  funext i
  fin_cases i <;> simp [product,Dzero]

omit [Module ℂ X] in
theorem square (x : Both X) : wholeParity (wholeParity x) = x := by
  funext i
  fin_cases i <;> simp [wholeParity,signMinus,parity2]

theorem negated (f g : ℂ × ℂ) (x : Both X) :
    wholeParity (product f g x) = -product f g (wholeParity x) := by
  funext i
  fin_cases i <;> simp [wholeParity,parityAdd,paritySub,parityScale,
    signMinus,product,Dneg,parityD]
  abel

def two (X : Type) [AddCommGroup X] [Module ℂ X] (f g : ℂ × ℂ) :
    KSBar.Complex (Both X) where
  d := ⟨⟨product f g,prodZero _ _⟩,productAdd _ _⟩
  P := {
    toFun := wholeParity
    map_zero' := by funext i j; fin_cases i <;> fin_cases j <;> simp [wholeParity,parity]
    map_add' x y := by
      funext i
      fin_cases i <;> simp [wholeParity,parityAdd] <;> abel }
  zero := productSquare f g
  grade := square
  odd := negated f g

end
end KSShift