import KSFullJetCocycles

namespace KSJet
open CategoryTheory CochainComplex.HomComplex KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : V → M →+ N} {G : V → N →+ P}
    (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (w : KSSections.Complex U C Z)

variable (a : KSSections.Map S T A B 1 F) (e : ∀ z, KSLane.signed (X z) (Y z) (F z))
    (b : KSSections.Map T U B C 1 G) (m : ∀ z, KSLane.signed (Y z) (Z z) (G z))
variable {N' : Type} [AddCommGroup N'] [Module ℂ N'] {B' : Weight N'} {T' : Model N'}
    {F' : V → M →+ N'} {G' : V → N' →+ P} {Y' : V → N' →+ N'}
    (v' : KSSections.Complex T' B' Y')
    (a' : KSSections.Map S T' A B' 1 F') (e' : ∀ z, KSLane.signed (X z) (Y' z) (F' z))
    (b' : KSSections.Map T' U B' C 1 G') (m' : ∀ z, KSLane.signed (Y' z) (Z z) (G' z))
    {L : V → M →+ P} (q : KSSections.Map S U A C 1 L)
    (h : ∀ z, KSLane.between (X z) (Z z) ((G z).comp (F z)) ((G' z).comp (F' z)) (L z))

include h in
theorem coboundary (p : V) :
    δ 1 2 (cochain u w q p) = ((composite u v w a e b m p -
      composite u v' w a' e' b' m' p : Cocycle _ _ 2) : Cochain _ _ 2) := by
  apply injective u w
  intro i j k
  rw [delta,applied,applied]
  change _ = atGrade u w (p:=p) (composite u v w a e b m p : Cochain _ _ 2) k -
    atGrade u w (p:=p) (composite u v' w a' e' b' m' p : Cochain _ _ 2) k
  rw [composeAt,composeAt]
  apply LinearMap.ext
  intro x
  obtain ⟨f,g,rfl⟩ := present x
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,sent]
  rw [←added]
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z => h z (f z)

include q h in
theorem equivalent (p : V) :
    CohomologyClass.mk (composite u v w a e b m p) =
    CohomologyClass.mk (composite u v' w a' e' b' m' p) := by
  rw [CohomologyClass.mk_eq_mk_iff,mem_coboundaries_iff _ 1 (by decide)]
  exact ⟨cochain u w q p,coboundary u v w a e b m v' a' e' b' m' q h p⟩

end
end KSJet