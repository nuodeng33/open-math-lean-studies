import KSFullSingleTestAll

namespace KSPartial
open CategoryTheory Filter Topology KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (stalk)
open KSRegular (Model)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N} {p : V}

/-- A deformation retract of coefficient families around one point.
Only the degree-lowering map needs a restricted neighbourhood. -/
structure Retract (p : V) (S : Model M) (A : Weight M) (X : V → M →+ M)
    (T : Model N) (B : Weight N) (Y : V → N →+ N) where
  π : M →+ N
  ι : N →+ M
  H : V → M →+ M
  forward : KSSections.Map S T A B 0 (fun _ => π)
  backward : KSSections.Map T S B A 0 (fun _ => ι)
  homotopy : KSLocalMove.acts p S S A A (-1) H
  split : ∀ x, π (ι x)=x
  pro : ∀ z x, π (X z x)=Y z (π x)
  sec : ∀ z y, X z (ι y)=ι (Y z y)
  cone : ∀ᶠ z in 𝓝 p, ∀ x, X z (H z x)+H z (X z x)=x-ι (π x)

variable (r : Retract p S A X T B Y)

theorem Retract.read (z : V) (x : N) : r.π (X z (r.ι x))=Y z x := by rw [r.pro,r.split]

include r in
theorem Retract.ordinary (u : KSSections.Complex S A X) : KSSections.Complex T B Y := by
  have t : Y = fun z => r.π.comp ((X z).comp r.ι) :=
    funext fun z => AddMonoidHom.ext fun x => (r.read z x).symm
  refine ⟨?_,?_⟩
  · rw [t]
    exact r.forward.regular.comp (u.analytic.comp r.backward.regular)
  intro z
  constructor
  · have m := (r.forward.graded z).comp ((u.graded z).moves.comp (r.backward.graded z))
    exact (m.equal (show (0:ℤ)+1+0=1 by decide)).agrees (r.read z)
  intro x
  rw [←r.read z x,←r.pro,(u.graded z).closed,map_zero]

end
end KSPartial