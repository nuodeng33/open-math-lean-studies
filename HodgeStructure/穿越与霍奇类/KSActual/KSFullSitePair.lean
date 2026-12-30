import KSFullSiteCochain

namespace KSSite
open CategoryTheory Opposite KSProjection KSInvariant KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {k : Fin 6} {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {p : V} {i j d : ℤ}

open CochainComplex.HomComplex
variable (k : Fin 6) (a : Stage S A X F) (b : Stage T B Y G)
    {f : V → M →+ N} (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {g : V → N →+ P} (r : KSSections.Map T U B C 1 g)
    (t : intertwines G H g) (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))

def pair : Cocycle (object k a) (object k c) 2 :=
  (cycle k a b m n e).comp (cycle k b c r t v) (by decide)

theorem atPair (i : ℤ) :
    ((pair k a b m n e c r t v : Cochain (object k a) (object k c) 2)).v i (i+1+1) (by omega) =
      arrow k a b m n i ≫ arrow k b c r t (i+1) :=
  Cochain.comp_v (cochain k a b m n) (cochain k b c r t) (show (1:ℤ)+1=2 by decide) i (i+1) (i+1+1) rfl rfl

end
end KSSite