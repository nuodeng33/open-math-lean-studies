import KSFullSpineAll

namespace KSPairs
open KSLane KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSBlock (defaultD)
variable {A A' B' C' : Type} [AddCommGroup A] [AddCommGroup A']
  [AddCommGroup B'] [AddCommGroup C']

def distinct (D : V → A →+ A) (E : V → B' →+ B')
    (f : V → A →+ B') := ¬KSLane.null (D 0) (E 0) (f 0)

def tested (D : V → A →+ A) (E : V → B' →+ B')
    (f g : V → A →+ B') :=
  (∀ z, KSLane.null (D z) (E z) (f z-g z)) ∧
    distinct D E f ∧ distinct D E g

theorem test {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {U : KSDeck.System X} {P Q : (KSPlane.grid X).Total}
    {D : V → A →+ A} {E : V → B' →+ B'} {K : V → Prop}
    {F G : V → A →+ B'} {H : V → (KSPlane.grid X).Total → A →+ B'}
    (h : KSPorts.verified (U:=U) P Q D E K F G H) (k : K 0) :
    tested D E F G :=
  ⟨KSPorts.difference P Q D E K F G H h,h.1 0 k⟩

theorem one {D : V → A →+ A} {E : V → B' →+ B'} {F : Bool → V → A →+ B'}
    (h : tested D E (F false) (F true)) (i : Bool) :
    distinct D E (F i) := by
  cases i
  · exact h.2.1
  exact h.2.2

end
end KSPairs