import KSFullTurnCompare

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V Data Sec)
open KSPlane (grid nerve)
open KSUnary (ProductRule)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
variable {A' B' C' : Type}
    [AddCommGroup A'] [Module ℂ A'] [FiniteDimensional ℂ A']
    [AddCommGroup B'] [Module ℂ B'] [FiniteDimensional ℂ B']
    [AddCommGroup C'] [Module ℂ C'] [FiniteDimensional ℂ C']
variable {U : KSDeck.System A} {W : KSDeck.System B} {Z : KSDeck.System C}
    {U' : KSDeck.System A'} {W' : KSDeck.System B'} {Z' : KSDeck.System C'}

structure Diagram (P : ProductRule U.data W.data Z.data)
    (Q : ProductRule W'.data U'.data Z'.data) (R : Map Z Z') where
  first : Map U U'
  second : Map W W'
  compare : ∀ x y, Q.value (second.lin y) (first.lin x) = R.lin (P.value x y)

namespace Diagram

variable {P : ProductRule U.data W.data Z.data}
    {Q : ProductRule W'.data U'.data Z'.data} {R : Map Z Z'} (D : Diagram P Q R)
    {F : V → A} {G : V → B}

def reversed (b : Bool) (x : KSArrow.Realization U b F) (y : KSArrow.Realization W (!b) G) :
    (grid C').Total := by
  cases b
  · exact Q.multiply true (D.second.reverse y).val (D.first.reverse x).val
  exact Q.multiply false (D.second.reverse y).val (D.first.reverse x).val

omit [FiniteDimensional ℂ C] in
theorem reverseActual (b : Bool) (x : KSArrow.Realization U b F)
    (y : KSArrow.Realization W (!b) G) :
    KSPlane.displays Z'.data (fun z => R.lin (P.value (F z) (G z))) (D.reversed b x y) := by
  have e : (fun z => R.lin (P.value (F z) (G z))) =
      fun z => Q.value (D.second.lin (G z)) (D.first.lin (F z)) :=
    funext fun _ => (D.compare _ _).symm
  rw [e]
  cases b
  · exact Q.constant (D.second.reverse y).property (D.first.reverse x).property
  exact Q.constant (D.second.reverse y).property (D.first.reverse x).property

end Diagram

end
end KSTurn