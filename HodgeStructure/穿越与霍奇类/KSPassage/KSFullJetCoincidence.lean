import KSFullJetProducts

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
open DerivedCategory
variable (p : V) [HasDerivedCategory.{1} (Cat p)]

include q h in
theorem equalPair : two u v w a e b m p = two u v' w a' e' b' m' p := by
  rw [identified,identified,represented,represented,
    equivalent u v w a e b m v' a' e' b' m' q h p]

theorem compare {J : KSTranslate.Transport M} {J' : KSTranslate.Transport P}
    (z : KSNetwork.pair S U A C X Z J J' (fun y => (G y).comp (F y))
        (fun y => (G' y).comp (F' y))) : two u v w a e b m p = two u v' w a' e' b' m' p := by
  obtain ⟨D,H,_,r⟩ := z
  exact equalPair u v w a e b m v' a' e' b' m' H r p

end
end KSJet