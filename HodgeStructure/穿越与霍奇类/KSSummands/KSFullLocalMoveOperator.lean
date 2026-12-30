import KSFullBoxBlockFunctor

namespace KSLocalMove
open CategoryTheory Filter Topology KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {p : V} {i j d : ℤ}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : V → M →+ N} {G : V → M →+ M}

/-- One open neighbourhood may be chosen for a point and a given section.
For product modules the same neighbourhood still works for all labels. -/
structure acts (p : V) (S : Model M) (T : Model N) (A : Weight M) (B : Weight N)
    (d : ℤ) (F : V → M →+ N) : Prop where
  scalar : ∀ z (a : ℂ) x, F z (a • x)=a • (F z x)
  ok : ∀ (i : ℤ) {f : V → M}, defined p S A i f →
    defined p T B (i+d) (fun z => F z (f z))

theorem ofGlobal (p : V) (a : KSSections.Map S T A B d F) :
    acts p S T A B d F :=
  ⟨a.regular.scales,fun _ _ u => defined.apply a u rfl⟩

variable (a : acts p S T A B d F) (e : i+d=j)

include a e in
theorem acts.apply {f : V → M} (u : defined p S A i f) :
    defined p T B j (fun z => F z (f z)) := by
  subst j
  exact a.ok _ u

end
end KSLocalMove