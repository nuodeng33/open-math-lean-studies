import KSFullCellRead

namespace KSCell
open KSOperator KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ Data V Sec)
open KSPlane (grid Cell)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
variable {U : Data A} {W : Data B} {Z : Data C}

variable {b c : Bool} (P : ProductRule U W Z)
    (x : Arrow (pair U b)) (y : Arrow (pair W c))
    {n : ℕ} (w : Cell n) (m : Γ) (z : V)

theorem openSlot (i j : Fin 4) :
    (((P.packed b c).entry x y i j (word w)) m).val z =
      weave (asFunction P) (before x w m z) (after y w m z) i j := by
  rw [Coupling.entry,twistEval]
  rfl

theorem readout (b : Bool) (x : Arrow (pair U b)) (y : Arrow (pair W (!b))) :
    take (P.multiply b x y) w m z =
      choose b (mask n (weave (asFunction P) (before x w m z) (after y w m z))) := by
  rw [←chooseMask]
  cases b
  · funext i j
    change (mask n (((P.packed false true).full x y).initial (word w) m) i j).val z = _
    rw [maskEval]
    exact congrArg (fun X => mask n X i j) (funext fun a => funext fun d =>
      openSlot P x y w m z a d)
  funext i j
  change (mask n (((P.packed true false).full x y).swap.initial (word w) m) i j).val z = _
  rw [maskEval]
  apply congrArg (fun X => mask n X i j)
  funext a d
  change (twist a d ((P.packed true false).entry x y d a (word w)) m).val z = _
  rw [twistEval,openSlot]
  rfl

end
end KSCell