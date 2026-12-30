import KSFullDgCanonical

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ Data V Sec)
open KSPlane (grid Cell)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
variable {U : Data A} {W : Data B} {Z : Data C}

open KSOperator KSCell

def stream {b : Bool} (x : Arrow (pair U b)) (m : Γ) (z : V) : Word → Box A :=
  fun s => letters x s m z

variable (T : KSDeck.System A) (S : KSDeck.System B) (R : KSDeck.System C)
  (b : Bool) {n : ℕ} (w : Cell n) (m : Γ) (z : V)

theorem actualStart (x : Arrow (pair T.data b)) (y : Arrow (pair (T.hom S).data (!b))) :
    sourceMap (R:=ℂ) (KSCell.take ((applyRule T S).multiply b x y) w m z) =
      full (first (R:=ℂ) b) fromOne (stream x m z) (stream y m z) n (word w) := by
  rw [beginning]
  exact KSCell.start T S b w m z x y

theorem actualMiddle (x : Arrow (pair (T.hom S).data b))
    (y : Arrow (pair (S.hom R).data (!b))) :
    middleMap (choose b (KSCell.take ((composeRule T S R).multiply b x y) w m z)) =
      full fromOne intoOne (stream x m z) (stream y m z) n (word w) := by
  rw [crossing]
  exact KSCell.between T S R b w m z x y

theorem actualEnd (x : Arrow (pair (T.hom S).data b))
    (y : Arrow (pair (S.hom KSDeck.System.constant).data (!b))) :
    targetMap (KSCell.take ((composeRule T S KSDeck.System.constant).multiply b x y) w m z) =
      full intoOne (last b) (stream x m z) (stream y m z) n (word w) := by
  rw [ending]
  exact KSCell.finish T S b w m z x y

end
end KSDg