import KSFullJetCoincidence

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

variable (s : KSSections.Complex (simple M) A X)
    (a : KSSections.Map (simple M) T A B 1 F)
    (e : ∀ z, KSLane.signed (X z) (Y z) (F z))
    (b : KSSections.Map T U B C 1 G) (m : ∀ z, KSLane.signed (Y z) (Z z) (G z))
open DerivedCategory
variable (p : V) [HasDerivedCategory.{1} (Cat p)]

theorem nonzero {d : ℤ} (c : KSBlade.bounded A d)
    (h : KSHit.sees A (X p) (Z p) ((G p).comp (F p))) :
    two s v w a e b m p ≠ 0 := by
  rw [identified]
  let : (stalk s p).IsKProjective := qualified s c p
  exact fun z => noBoundary v w s a e b m h (zeroImplies _ z)

end
end KSJet