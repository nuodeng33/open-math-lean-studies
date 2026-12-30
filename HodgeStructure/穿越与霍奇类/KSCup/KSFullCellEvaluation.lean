import KSFullCellProducts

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

variable (T : KSDeck.System A) (S : KSDeck.System B) (R : KSDeck.System C)
  (b : Bool) {n : ℕ} (w : Cell n) (m : Γ) (z : V)

theorem start (x : Arrow (pair T.data b)) (y : Arrow (pair (T.hom S).data (!b))) :
    sourceMap (R:=ℂ) (take ((applyRule T S).multiply b x y) w m z) =
      beginMap b (before x w m z) (suffix y w m z) := by
  rw [readout]
  exact (beginMapDegree b (before x w m z) (after y w m z) n).symm

theorem between (x : Arrow (pair (T.hom S).data b)) (y : Arrow (pair (S.hom R).data (!b))) :
    middleMap (choose b (take ((composeRule T S R).multiply b x y) w m z)) =
      middle (before x w m z) (suffix y w m z) := by
  rw [readout,chooseTwice]
  exact (middleDegree (before x w m z) (after y w m z) n).symm

theorem finish (x : Arrow (pair (T.hom S).data b))
    (y : Arrow (pair (S.hom KSDeck.System.constant).data (!b))) :
    targetMap (take ((composeRule T S KSDeck.System.constant).multiply b x y) w m z) =
      endMap b (before x w m z) (suffix y w m z) := by
  rw [readout]
  exact (endMapDegree b (before x w m z) (after y w m z) n).symm

end
end KSCell