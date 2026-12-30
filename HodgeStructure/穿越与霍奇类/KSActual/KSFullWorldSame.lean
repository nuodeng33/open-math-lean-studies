import KSFullWorldArrow

namespace KSWorld
open CategoryTheory KSProjection KSDown KSSite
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
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSStem (coefficient down)
open KSPin (piece R)
variable (k : Fin 6) (a : Stage S A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex DerivedCategory
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))

variable {N' : Type} [AddCommGroup N'] [Module ℂ N']
    {T' : Model N'} {B' : Weight N'} {Y' : V → N' →+ N'} {G' : Transport N'}
    (b' : Stage T' B' Y' G') {f' : V → M →+ N'} {g' : V → N' →+ P}
    (m' : KSSections.Map S T' A B' 1 f') (n' : intertwines F G' f')
    (e' : ∀ z, KSLane.signed (X z) (Y' z) (f' z))
    (r' : KSSections.Map T' U B' C 1 g') (t' : intertwines G' H g')
    (v' : ∀ z, KSLane.signed (Y' z) (Z z) (g' z))

theorem same (w : related a c b b' m r m' r' n t n' t' k) :
    path k a b c m n e r t v=path k a b' c m' n' e' r' t' v' := by
  rw [sequence,sequence,KSJet.represented,KSJet.represented,
    KSSite.equal k a b m n e c r t v b' m' n' e' r' t' v' w]

end
end KSWorld