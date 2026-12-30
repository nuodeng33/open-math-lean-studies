import KSFullFrameTransport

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

def partialAt (k : ℕ) (H : (KSPlane.grid A).Total) :=
  (firstMap z A).realizes k (read T m z H)

theorem transported (H : (KSPlane.grid A).Total) (p : ℕ) (s : Word) :
    atBoth (T.U a (KSPlane.sector m z)) (read T m z H p (addAll a s)) =
      read T (m+a.1) (KSDeck.shift a.2 z) H p s :=
  funext fun i => funext fun j => KSInflate.equivariance T m z H p a s i j

theorem fromDouble (k : ℕ) (H : (KSPlane.grid A).Total) (x : KSBar.Group (Both ℂ)) :
    slide a (T.U a (KSPlane.sector m z)).toLinearMap.toAddMonoidHom
      (partialAt z T m k H x) =
      partialAt (KSDeck.shift a.2 z) T (m+a.1) k H
        (slide a (AddMonoidHom.id _) x) := by
  let R := T.U a (KSPlane.sector m z)
  exact KSAction.applies a (AddMonoidHom.id _) R.toLinearMap.toAddMonoidHom _ _
    (firstMap z A) (firstMap (KSDeck.shift a.2 z) A)
    (atBoth R) (onTwo z a) (KSInflate.focus T m z H)
      (KSInflate.focus T (m+a.1) (KSDeck.shift a.2 z) H)
      (transported z a T m H) (sourceNatural R) k x

def lastAt (k : ℕ) (H : (KSPlane.grid (A →ₗ[ℂ] ℂ)).Total) :=
  (lastMap z A).realizes k (read (KSPush.dual T) m z H)

theorem toDouble (k : ℕ) (H : (KSPlane.grid (A →ₗ[ℂ] ℂ)).Total) (x : KSBar.Group A) :
    slide a (AddMonoidHom.id _) (lastAt z T m k H x) =
      lastAt (KSDeck.shift a.2 z) T (m+a.1) k H
        (slide a (T.U a (KSPlane.sector m z)).toLinearMap.toAddMonoidHom x) := by
  let R := T.U a (KSPlane.sector m z)
  let D := KSPush.dual T
  exact KSAction.applies a R.toLinearMap.toAddMonoidHom (AddMonoidHom.id _) _ _
    (lastMap z A) (lastMap (KSDeck.shift a.2 z) A)
    (atBoth (D.U a (KSPlane.sector m z))) (onPlain R) (KSInflate.focus D m z H)
      (KSInflate.focus D (m+a.1) (KSDeck.shift a.2 z) H)
      (transported z a D m H) (targetNatural R) k x

end
end KSFrame