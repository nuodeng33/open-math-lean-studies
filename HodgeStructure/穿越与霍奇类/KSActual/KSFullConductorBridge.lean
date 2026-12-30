import KSFullConductorPair

namespace KSConductor
open CategoryTheory Opposite KSProjection KSDown KSSite KSValuation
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
variable (k : Fin 6) (p : V) (a : Stage S A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))

variable [HasDerivedCategory.{1} (KSJet.Cat p)]

theorem reduction
    (z : KSJet.represented (pair k a b m n e c r t v)=0) :
    KSJet.two a.space b.space c.space m e r v p=0 := by
  let := KSValuation.limit k p
  let := KSValuation.colimit k p
  rw [KSJet.identified]
  exact reflected (atLift k p) (identify k p a) (identify k p c)
    _ _ (intertwine k p a b c m n e r t v) z

end
end KSConductor