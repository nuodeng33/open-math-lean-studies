import KSFullTurningTwist

namespace KSRealign
open Filter Topology KSRegular KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
open KSTurning (Twist)
open KSDown (Stage)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : Transport M} {G : Transport N} {d i : ℤ}
    {u : V → M →+ N}

/-- Stability of the coefficient model under holomorphic substitution.
Both concrete section models satisfy it. -/
def stable (S : Model M) :=
  ∀ f : V → V, ContDiff ℂ ω f → ∀ p x, S.ok (f p) x → S.ok p (x ∘ f)

theorem finite (M : Type) [AddCommGroup M] [Module ℂ M] : stable (simple M) :=
  fun _ h _ _ e => FiniteAt.pre h e

theorem product (I M : Type) [AddCommGroup M] [Module ℂ M] : stable (each I M) :=
  fun _ h _ _ e i => FiniteAt.pre h (e i)

variable (q : KSLocale.Axes)

theorem selected (a : stable S) (b : stable T) (h : Morph S T u) :
    Morph S T (u ∘ q.f) := by
  refine ⟨fun z => h.scales (q.f z),?_⟩
  intro p x t
  have y : S.ok (q.g (q.f p)) x := (q.gf p).symm ▸ t
  have e := h.sends (a q.g q.reverse (q.f p) x y)
  apply T.equal (b q.f q.forward p _ e)
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply,q.gf]

theorem arrow (a : stable S) (b : stable T) (h : KSSections.Map S T A B d u) :
    KSSections.Map S T A B d (u ∘ q.f) :=
  ⟨selected q a b h.regular,fun z => h.graded (q.f z)⟩

theorem complex (a : stable S) (h : KSSections.Complex S A X) :
    KSSections.Complex S A (X ∘ q.f) :=
  ⟨selected q a a h.analytic,fun z => h.graded (q.f z)⟩

theorem germ (a : stable S) {p : V} {x : V → M} {f : V → V} (b : ContDiff ℂ ω f)
    (h : KSPin.defined (f p) S A i x) : KSPin.defined p S A i (x ∘ f) := by
  filter_upwards [b.continuous.continuousAt.eventually h] with z t
  exact ⟨t.1,a f b z x t.2⟩

theorem unroll (a : stable S) {p : V} {x : V → M}
    (h : KSPin.defined p S A i x) : KSPin.defined (q.f p) S A i (x ∘ q.g) :=
  germ a q.reverse (by rw [q.gf]; exact h)

end
end KSRealign