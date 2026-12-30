import KSFullShiftLetters

namespace KSImplement
open KSModel KSShift KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (f g : ℂ × ℂ)

def make (U : KSBar.Complex X) (A : KSBar.Complex Y) (B : KSBar.Complex Z)
    (F : X → Y →ₗ[ℂ] Z)
    (a : ∀ x y, F (x+y) = F x+F y)
    (p : ∀ x m, B.P (F x m) = F (U.P x) (A.P m))
    (d : ∀ x m, F (U.d x) m = B.d (F x m) - B.P (F x (A.P (A.d m)))) :
    KSModel.Tensor A B U where
  read := {
    toFun x := (F x).toAddMonoidHom
    map_zero' := by
      have z := a 0 0
      rw [zero_add] at z
      rw [left_eq_add.mp z]
      rfl
    map_add' x y := by rw [a]; rfl }
  sign := p
  diff := d

theorem addFrom (a b : Box (Y →ₗ[ℂ] Z)) :
    fromOne (a+b) = fromOne a + fromOne b := by
  apply LinearMap.ext
  intro x
  simp [fromOne,Fin.sum_univ_four,revertRow]
  abel

theorem addInto (a b : Box (Y →ₗ[ℂ] Z)) :
    intoOne (a+b) = intoOne a + intoOne b := rfl

def outgoing :
    KSModel.Tensor (one X f) (plain Y) (one (X →ₗ[ℂ] Y) f) := by
  refine make _ _ _ fromOne addFrom ?_ ?_
  · intro a x
    change fromOne a x = fromOne (-parity a) (-parity x)
    simp [fromOne,Fin.sum_univ_four,revertRow,parity]
  intro a x
  change fromOne (D f a) x = 0 - fromOne a (-parity (D f x))
  rw [fromOneD,map_neg,sub_neg_eq_add,zero_add]

def incoming :
    KSModel.Tensor (plain X) (one Y g) (one (X →ₗ[ℂ] Y) g) := by
  refine make _ _ _ intoOne addInto ?_ ?_
  · intro a x
    change -parity (intoOne a x) = intoOne (-parity a) x
    funext j
    fin_cases j <;> simp [parity,intoOne]
  intro a x
  change intoOne (D g a) x = D g (intoOne a x) - -parity (intoOne a 0)
  rw [intoOneD,map_zero]
  funext j
  fin_cases j <;> simp [parity]

end
end KSImplement