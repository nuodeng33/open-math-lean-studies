import KSFullSpliceBinary

namespace KSSplice
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSSingle (coords)
open KSShift (two plain)
open KSImplement (incoming outgoing)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

def drop : KSModel.Tensor (two ℂ (coords false z) (coords true z))
    (KSShift.one X (coords (!b) z)) (KSShift.one X (coords b z)) := by
  cases b
  · exact KSImplement.removeFirst (coords false z) (coords true z)
  exact KSImplement.removeSecond (coords false z) (coords true z)

def join : KSModel.Tensor (KSShift.one X (coords b z))
    (two ℂ (coords false z) (coords true z)) (KSShift.one (X →ₗ[ℂ] ℂ) (coords (!b) z)) := by
  cases b
  · exact KSImplement.insertSecond (coords false z) (coords true z)
  exact KSImplement.insertFirst (coords false z) (coords true z)

def cross : KSModel.Tensor (KSShift.one X (coords b z)) (KSShift.one Y (coords (!b) z))
    (two (X →ₗ[ℂ] Y) (coords false z) (coords true z)) := by
  cases b
  · exact KSImplement.middle (coords false z) (coords true z)
  exact KSImplement.middleOther (coords false z) (coords true z)

theorem dropValue (x : Box X) :
    (drop z b).read x = (KSDg.first (R:=ℂ) b x).toAddMonoidHom := by
  cases b <;> rfl

theorem joinValue (x : Box (X →ₗ[ℂ] ℂ)) :
    (join z b).read x = (KSDg.last b x).toAddMonoidHom := by
  cases b <;> rfl

theorem crossValue (x : Both (X →ₗ[ℂ] Y)) :
    (cross z b).read x = (middleMap (choose b x)).toAddMonoidHom := by
  cases b <;> rfl

end
end KSSplice