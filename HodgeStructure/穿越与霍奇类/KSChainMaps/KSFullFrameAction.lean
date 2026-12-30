import KSFullActionNatural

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

def atBox (e : A ≃ₗ[ℂ] A) : Box A →+ Box A :=
  (KSHomotopy.once e.toLinearMap).toAddMonoidHom

def atBoth (e : A ≃ₗ[ℂ] A) : Both A →+ Both A :=
  (KSHomotopy.both e.toLinearMap).toAddMonoidHom

theorem axes : coords b (KSDeck.shift a.2 z) = coords b z := by
  rw [←KSPlane.tangential,KSCob.fixes]
  cases b <;> rfl

theorem onPlain (e : A ≃ₗ[ℂ] A) :
    compatible e.toLinearMap.toAddMonoidHom (plain A) (plain A) :=
  ⟨fun _ => rfl,fun _ => map_zero _⟩

theorem onOne (e : A ≃ₗ[ℂ] A) :
    compatible (atBox e) (one A (coords b z)) (one A (coords b (KSDeck.shift a.2 z))) := by
  rw [axes z b a]
  refine ⟨?_,KSHomotopy.onceD _ _⟩
  intro x
  change act e.toLinearMap (-parity x) = -parity (act e.toLinearMap x)
  funext i
  fin_cases i <;> simp [act,parity]

theorem onTwo :
    compatible (AddMonoidHom.id (Both ℂ)) (two ℂ (coords false z) (coords true z))
      (two ℂ (coords false (KSDeck.shift a.2 z)) (coords true (KSDeck.shift a.2 z))) := by
  rw [axes z false a,axes z true a]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

end
end KSFrame