import KSFullFiveNull

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable {f g : A →+ B}

theorem minus (D : A →+ A) (E : B →+ B) (u : signed D E f) : signed D E (-f) := by
  intro x
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_neg,←neg_add,u x,neg_zero]

theorem pairOdd (D : A →+ A) (E : Bool → B →+ B)
    (u : signed D (E false) f) (v : signed D (E true) g) :
    signed D (both E) (pair f g) := by
  intro x
  funext i
  cases i
  · exact u x
  exact v x

theorem lineOdd (D : Bool → A →+ A) (E : B →+ B)
    (u : signed (D false) E f) (v : signed (D true) E g) :
    signed (both D) E (line f g) := by
  intro x
  change E (f (x false)+g (x true)) + (f (D false (x false))+g (D true (x true))) = 0
  rw [map_add,add_add_add_comm,u _,v _,zero_add]

theorem tableOdd (D : Bool → A →+ A) (E : Bool → B →+ B)
    {F : Bool → Bool → A →+ B} (u : ∀ j i, signed (D i) (E j) (F j i)) :
    signed (both D) (both E) (table F) := by
  intro x
  funext i
  exact lineOdd D (E i) (u i false) (u i true) x

end
end KSFive