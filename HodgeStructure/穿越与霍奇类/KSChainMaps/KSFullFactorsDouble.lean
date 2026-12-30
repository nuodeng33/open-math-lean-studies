import KSFullFactorsSingle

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
theorem removing {L : Γ → V → Word → Box A} (h : carried b T L)
    (x : KSBar.Group (Both ℂ)) :
    slide a (atBox (T.U a (sector m z))) (leg (KSSplice.drop z b) (L m z) x) =
    leg (KSSplice.drop (KSDeck.shift a.2 z) b) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (AddMonoidHom.id _) x) := by
  let R := T.U a (sector m z)
  refine KSAction.applies a (AddMonoidHom.id _) (atBox R) _ _
    (KSSplice.drop z b) (KSSplice.drop (KSDeck.shift a.2 z) b)
    (atBox R) (onTwo z a) (focus z b T m h) (focus _ b T _ h)
    (movesAt z b a T m h) ?_ 3 x
  intro v t
  rw [KSSplice.dropValue,KSSplice.dropValue]
  exact dropping b R v t

theorem adding {L : Γ → V → Word → Box (A →ₗ[ℂ] ℂ)}
    (h : carried (!b) (KSPush.dual T) L) (x : KSBar.Group (Box A)) :
    slide a (AddMonoidHom.id _) (leg (KSSplice.join z b) (L m z) x) =
    leg (KSSplice.join (KSDeck.shift a.2 z) b) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (atBox (T.U a (sector m z))) x) := by
  let R := T.U a (sector m z)
  let P := KSPush.dual T
  refine KSAction.applies a (atBox R) (AddMonoidHom.id _) _ _
    (KSSplice.join z b) (KSSplice.join (KSDeck.shift a.2 z) b)
    (atBox (P.U a (sector m z))) (onOne z b a R) (focus z (!b) P m h) (focus _ (!b) P _ h)
    (movesAt z (!b) a P m h) ?_ 3 x
  intro v t
  rw [KSSplice.joinValue,KSSplice.joinValue]
  exact (adjoining b R v t)

end
end KSFactors