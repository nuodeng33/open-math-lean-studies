import KSFullPatchingArbitrary

namespace KSPatching
open KSProjection KSInvariant KSRegular KSTranslate KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSSections (Open degree)
open KSLevel (Weight)
open KSPatch (D)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {k : Fin 6} {Ω Ψ Θ : Domain} {U : Open}
    {S : Model M} {T : Model N} {R : Model P} {i j d : ℤ}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : Transport M} {G : Transport N} {H : Transport P}

variable (h : Sheet k Ω U) (u : Stage S A X F) (v : Stage T B Y G)

variable (f : V → M →+ N) (d : ℤ → ℤ) (p : V)

def fills (k : Fin 6) (Ω : Domain) (i : ℤ) :=
  ∃ (L : fixed k Ω u i →ₗ[functions Ω] fixed k Ω v (d i))
    (R : fixed k Ω u (i+1) →ₗ[functions Ω] fixed k Ω v (d i+1)),
    ∀ x : fixed k Ω u i, ∀ y : above k Ω, f y.val (x.val.val y) =
      Y y.val ((L x).val.val y)+(R (differential u k Ω i x)).val.val y

def survives (k : Fin 6) :=
  ∃ i : ℤ, ∃ Ω : Domain, planeMap k p ∈ Ω ∧
    ∀ Ψ : Domain, Ψ ≤ Ω → planeMap k p ∈ Ψ → ¬fills u v f d k Ψ i

include h in
theorem test (w : fills u v f d k Ω i) :
    ∃ (L : degree U S A i →ₗ[KSSections.ring U] degree U T B (d i))
      (R : degree U S A (i+1) →ₗ[KSSections.ring U] degree U T B (d i+1)),
      ∀ x : degree U S A i, ∀ z : U, f z.val (x.val z) =
        Y z.val ((L x).val z)+(R (KSSections.boundary u.space U i x)).val z := by
  obtain ⟨L,R,e⟩ := w
  refine ⟨localize h u v L,localize h u v R,?_⟩
  intro x z
  rw [atPoint,afterDifferential,←preserved h u x z]
  exact e (inject h u i x) (h.up z)

theorem survivesOf (k : Fin 6) (c : KSFibre.cannot A X u.space T B Y f d p) :
    survives u v f d p k := by
  obtain ⟨i,O,t,m⟩ := c
  obtain ⟨L,r,l,o⟩ := localSheet k t
  refine ⟨i,image k L,⟨p,r,rfl⟩,?_⟩
  intro Ψ e a w
  exact m _ (inf_le_left.trans l) ⟨r,a⟩ (test (o.restrict e) u v f d w)

end
end KSPatching