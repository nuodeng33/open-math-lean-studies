import KSFullFactorsMovement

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

open KSImplement (outgoing incoming)
open KSSplice (leg)
variable {L : Γ → V → Word → Box (A →ₗ[ℂ] B)}

theorem fromOneSlide (h : carried b (T.hom S) L) (x : KSBar.Group (Box A)) :
    slide a (S.U a (sector m z)).toLinearMap.toAddMonoidHom
      (leg (outgoing (coords b z)) (L m z) x) =
    leg (outgoing (coords b (KSDeck.shift a.2 z))) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (atBox (T.U a (sector m z))) x) := by
  let R := T.U a (sector m z)
  let Q := S.U a (sector m z)
  exact KSAction.applies a (atBox R) Q.toLinearMap.toAddMonoidHom _ _
    (outgoing (coords b z)) (outgoing (coords b (KSDeck.shift a.2 z)))
    (atBox (LinearEquiv.arrowCongr R Q)) (onOne z b a R)
    (focus z b (T.hom S) m h) (focus _ b (T.hom S) _ h)
    (movesAt z b a (T.hom S) m h) (out R Q) 3 x

theorem intoOneSlide (h : carried b (T.hom S) L) (x : KSBar.Group A) :
    slide a (atBox (S.U a (sector m z)))
      (leg (incoming (coords b z)) (L m z) x) =
    leg (incoming (coords b (KSDeck.shift a.2 z))) (L (m+a.1) (KSDeck.shift a.2 z))
      (slide a (T.U a (sector m z)).toLinearMap.toAddMonoidHom x) := by
  let R := T.U a (sector m z)
  let Q := S.U a (sector m z)
  exact KSAction.applies a R.toLinearMap.toAddMonoidHom (atBox Q) _ _
    (incoming (coords b z)) (incoming (coords b (KSDeck.shift a.2 z)))
    (atBox (LinearEquiv.arrowCongr R Q)) (onPlain R)
    (focus z b (T.hom S) m h) (focus _ b (T.hom S) _ h)
    (movesAt z b a (T.hom S) m h) (into R Q) 3 x

end
end KSFactors