import KSFullFrameSource

namespace KSFrame
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Δ Lift)
open KSSingle (coords)
open KSShift (one two plain)
open KSAction (compatible slide)
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (z : V) (b : Bool) (a : Δ)

open KSInflate (read model)
open KSSplice (firstMap lastMap cross)
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  {U : KSDeck.System A} {W : KSDeck.System B} (T : Lift U) (S : Lift W) (m : Γ)

def middleAt (k : ℕ) (H : (KSPlane.grid (A →ₗ[ℂ] B)).Total) :=
  (cross z b).realizes k (read (T.hom S) m z H)

theorem via (k : ℕ) (H : (KSPlane.grid (A →ₗ[ℂ] B)).Total) (x : KSBar.Group (Box A)) :
    slide a (atBox (S.U a (KSPlane.sector m z))) (middleAt z b T S m k H x) =
      middleAt (KSDeck.shift a.2 z) b T S (m+a.1) k H
        (slide a (atBox (T.U a (KSPlane.sector m z))) x) := by
  let R := T.U a (KSPlane.sector m z)
  let L := S.U a (KSPlane.sector m z)
  let D := T.hom S
  refine KSAction.applies a (atBox R) (atBox L) _ _
    (cross z b) (cross (KSDeck.shift a.2 z) b)
    (atBoth (LinearEquiv.arrowCongr R L)) (onOne z b a R) (KSInflate.focus D m z H)
      (KSInflate.focus D (m+a.1) (KSDeck.shift a.2 z) H)
      (transported z a D m H) ?_ k x
  intro r t
  rw [KSSplice.crossValue,KSSplice.crossValue,choosing]
  exact middleNatural R L (KSOperator.choose b r) t

end
end KSFrame