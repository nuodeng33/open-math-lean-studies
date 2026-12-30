import KSFullSitePair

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
variable {N' : Type} [AddCommGroup N'] [Module ℂ N']
    {T' : Model N'} {B' : Weight N'} {Y' : V → N' →+ N'} {G' : Transport N'}
    (b' : Stage T' B' Y' G') {f' : V → M →+ N'} {g' : V → N' →+ P}
    (m' : KSSections.Map S T' A B' 1 f') (n' : intertwines F G' f')
    (e' : ∀ z, KSLane.signed (X z) (Y' z) (f' z))
    (r' : KSSections.Map T' U B' C 1 g') (t' : intertwines G' H g')
    (v' : ∀ z, KSLane.signed (Y' z) (Z z) (g' z))

theorem equal (w : related a c b b' m r m' r' n t n' t' k) :
    CohomologyClass.mk (pair k a b m n e c r t v) =
      CohomologyClass.mk (pair k a b' m' n' e' c r' t' v') := by
  obtain ⟨L,h,u,q⟩ := w
  rw [CohomologyClass.mk_eq_mk_iff,mem_coboundaries_iff _ 1 (by decide)]
  refine ⟨cochain k a c h u,?_⟩
  apply Cochain.ext
  intro i j s
  have d : j=i+1+1 := by omega
  subst d
  rw [delta,Cocycle.coe_sub,Cochain.sub_v,atPair,atPair]
  apply eq_sub_iff_add_eq.mpr
  apply mapOf k a c
  exact fun Ω => q Ω i

end
end KSSite