import KSFullFactorsPanels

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

open KSFrame (partialAt lastAt middleAt)

def launch :=
  ∀ (z : V) (a : Δ) (m : Γ) (k : ℕ) (H : (KSPlane.grid A).Total) (x : KSBar.Group (Both ℂ)),
    slide a (T.U a (sector m z)).toLinearMap.toAddMonoidHom (partialAt z T m k H x) =
      partialAt (KSDeck.shift a.2 z) T (m+a.1) k H
        (slide a (AddMonoidHom.id _) x)

def arrive :=
  ∀ (z : V) (a : Δ) (m : Γ) (k : ℕ) (H : (KSPlane.grid (A →ₗ[ℂ] ℂ)).Total) (x : KSBar.Group A),
    slide a (AddMonoidHom.id _) (lastAt z T m k H x) =
      lastAt (KSDeck.shift a.2 z) T (m+a.1) k H
        (slide a (T.U a (sector m z)).toLinearMap.toAddMonoidHom x)

def pass :=
  ∀ (z : V) (a : Δ) (m : Γ) (k : ℕ) (H : (KSPlane.grid (A →ₗ[ℂ] B)).Total)
      (x : KSBar.Group (Box A)),
    slide a (atBox (S.U a (sector m z))) (middleAt z b T S m k H x) =
      middleAt (KSDeck.shift a.2 z) b T S (m+a.1) k H
        (slide a (atBox (T.U a (sector m z))) x)

end
end KSFactors