import KSFullLocusDouble

namespace KSLocus
open Filter Topology KSLocale KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (onSheet labels both)
variable {J M : Type} [AddCommGroup M] [Module ℂ M]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {p : V} {i : ℤ}

open KSConductor (mapped)
open KSSite (object)
open KSDown (Stage)
variable {N : Type} [AddCommGroup N] [Module ℂ N] {T : Model N} {B : Weight N}
    {Y : V → N →+ N} {F : KSTranslate.Transport M} {G : KSTranslate.Transport N}

def lives (k : Fin 6) (a : Stage S A X F) (p : V) (i : ℤ) :=
  ¬((mapped k p).obj (object k a)).ExactAt i

theorem through (k : Fin 6) (a : Stage S A X F) (r : KSDeflate.Retract S A X T B Y)
    (w : KSReduced.realized k a r G) (p : V) (i : ℤ)
    (Q : Prop) (t : ∀ v : KSSections.Complex T B Y, ¬(KSJet.stalk v p).ExactAt i ↔ Q) :
    lives k a p i ↔ Q := by
  obtain ⟨e,_,_⟩ := w
  let b := (r.stage e a).space
  let := KSEscape.quasi a.space b p r
  unfold lives
  rw [←exactAt_iff_of_quasiIsoAt (KSConductor.identify k p a).hom,
    exactAt_iff_of_quasiIsoAt (KSEscape.collapse a.space b p r),t b]

end
end KSLocus