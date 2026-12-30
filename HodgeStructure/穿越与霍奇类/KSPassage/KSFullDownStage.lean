import KSFullInvariantSheaf

namespace KSDown
open KSProjection KSInvariant KSRegular KSTranslate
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

structure Stage (S : Model M) (A : Weight M) (X : V → M →+ M) (F : Transport M) : Prop where
  space : KSSections.Complex S A X
  equiv : Valid S A X F
  slides : ∀ (a : Δ) (z : V) (f : V → M), S.ok (shift a z) f → S.ok z (f ∘ shift a)

theorem one (u : KSSections.Complex (simple M) A X) (v : Valid (simple M) A X F) :
    Stage (simple M) A X F :=
  ⟨u,v,fun a _ _ h => FiniteAt.pre (KSPlane.shiftAnalytic a) h⟩

theorem many {I : Type} {A : Weight (I → M)} {X : V → (I → M) →+ (I → M)}
    {F : Transport (I → M)}
    (u : KSSections.Complex (each I M) A X) (v : Valid (each I M) A X F) :
    Stage (each I M) A X F :=
  ⟨u,v,fun a _ _ h i => FiniteAt.pre (KSPlane.shiftAnalytic a) (h i)⟩

scoped instance scalarAction (k : Fin 6) (Ω : Domain) (S : Model M) (A : Weight M) (i : ℤ) :
    Module (functions Ω) (degree (above k Ω) S A i) :=
  Module.compHom _ (includeAt k Ω)

variable (u : Stage S A X F)

def fixed (k : Fin 6) (Ω : Domain) (u : Stage S A X F) (i : ℤ) :
    Submodule (functions Ω) (degree (above k Ω) S A i) where
  carrier := {f | ∀ a x, f.val (deck a x)=F a x.val (f.val x)}
  zero_mem' := by
    intro a x
    exact (map_zero (F a x.val)).symm
  add_mem' := by
    intro f g h t a x
    change f.val (deck a x)+g.val (deck a x)=F a x.val (f.val x+g.val x)
    rw [h a x,t a x,map_add]
  smul_mem' := by
    intro r f h a x
    change (includeAt k Ω r).val (deck a x) • f.val (deck a x)=
      F a x.val ((includeAt k Ω r).val x • f.val x)
    rw [invariant,h a x,(u.equiv.hol a).scales]

theorem ext {f g : fixed k Ω u i} (e : ∀ x, f.val.val x=g.val.val x) :
    f=g := Subtype.ext (Subtype.ext (funext e))

theorem scales (r : functions Ω) (f : fixed k Ω u i) (x : above k Ω) :
    (r • f).val.val x=r.val (point k x) • f.val.val x := rfl

end
end KSDown