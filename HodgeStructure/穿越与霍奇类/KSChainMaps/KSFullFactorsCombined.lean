import KSFullFactorsDouble

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Δ Lift)
open KSSingle (coords)
open KSShift (one two plain)
open KSAction (compatible slide)
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (z : V) (b : Bool) (a : Δ)

open KSFrame (atBox atBoth moved onOne onPlain onTwo)

open KSPlane (sector Lift)
open KSShift (columns)
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {U : KSDeck.System A} {W : KSDeck.System B} (T : Lift U) (S : Lift W)
    (m : Γ)

open KSSplice (leg)
open KSImplement (incoming outgoing)
open KSPush (dual convert)

def removes (L : Γ → V → Word → Box A) :=
  ∀ z a m (x : KSBar.Group (Both ℂ)),
    slide a (atBox (T.U a (sector m z))) (leg (KSSplice.drop z b) (L m z) x) =
    leg (KSSplice.drop (KSDeck.shift a.2 z) b) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (AddMonoidHom.id _) x)

def inserts (L : Γ → V → Word → Box (A →ₗ[ℂ] ℂ)) :=
  ∀ z a m (x : KSBar.Group (Box A)),
    slide a (AddMonoidHom.id _) (leg (KSSplice.join z b) (L m z) x) =
    leg (KSSplice.join (KSDeck.shift a.2 z) b) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (atBox (T.U a (sector m z))) x)

def emits (L : Γ → V → Word → Box (A →ₗ[ℂ] B)) :=
  ∀ z a m (x : KSBar.Group (Box A)),
    slide a (S.U a (sector m z)).toLinearMap.toAddMonoidHom
      (leg (outgoing (coords b z)) (L m z) x) =
    leg (outgoing (coords b (KSDeck.shift a.2 z))) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (atBox (T.U a (sector m z))) x)

def absorbs (L : Γ → V → Word → Box (A →ₗ[ℂ] B)) :=
  ∀ z a m (x : KSBar.Group A),
    slide a (atBox (S.U a (sector m z)))
      (leg (incoming (coords b z)) (L m z) x) =
    leg (incoming (coords b (KSDeck.shift a.2 z))) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (T.U a (sector m z)).toLinearMap.toAddMonoidHom x)

end
end KSFactors