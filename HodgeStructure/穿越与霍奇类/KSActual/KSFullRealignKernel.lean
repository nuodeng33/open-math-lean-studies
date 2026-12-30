import KSFullRealignMultiplier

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

variable (q : KSLocale.Axes) (a : stable S)

theorem near {p : V} {r : V → Prop} (h : ∀ᶠ z in 𝓝 p, r z) :
    ∀ᶠ z in 𝓝 (q.f p), r (q.g z) := by
  have e := q.reverse.continuous.continuousAt (x:=q.f p)
  exact e.eventually (by rw [q.gf]; exact h)

theorem back {p : V} {r : V → Prop} (h : ∀ᶠ z in 𝓝 (q.f p), r z) :
    ∀ᶠ z in 𝓝 p, r (q.f z) := q.forward.continuous.continuousAt.eventually h

include a in
theorem solved {p : V} (h : KSCrop.solved S A X (q.f p) i) :
    KSCrop.solved S A (X ∘ q.f) p i := by
  intro x t z
  have e : ∀ᶠ y in 𝓝 (q.f p), X y ((x ∘ q.g) y)=0 := by
    filter_upwards [near q z] with y r
    simpa only [Function.comp_apply,q.fg] using r
  obtain ⟨u,g,d⟩ := h _ (unroll q a t) e
  refine ⟨u ∘ q.f,germ a q.forward g,?_⟩
  filter_upwards [back q d] with y r
  simpa only [Function.comp_apply,q.gf] using r

include a in
theorem exactRead {r : V → M →ₗ[ℂ] N} (c : KSResolve.ExactRead S A X r i) :
    KSResolve.ExactRead S A (X ∘ q.f) (r ∘ q.f) i := by
  refine ⟨fun z => c.descend (q.f z),fun z => c.highest (q.f z),
    fun j h p => solved q a (c.other j h (q.f p)),?_⟩
  intro p x t z
  have e : ∀ᶠ y in 𝓝 (q.f p), r y ((x ∘ q.g) y)=0 := by
    filter_upwards [near q z] with y w
    simpa only [Function.comp_apply,q.fg] using w
  obtain ⟨u,g,d⟩ := c.solve _ _ (unroll q a t) e
  refine ⟨u ∘ q.f,germ a q.forward g,?_⟩
  filter_upwards [back q d] with y w
  simpa only [Function.comp_apply,q.gf] using w

end
end KSRealign