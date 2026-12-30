import KSFullVanishingVertex

namespace KSVanishing
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeflate
open KSDeck (V)
open KSTranslate (Transport intertwines)
open KSRegular (Model)
open KSDown (Stage)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : KSLevel.Weight M} {B : KSLevel.Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : Transport M} {G : Transport N}

theorem known (k : Fin 6) (a : Stage S A X F) (r : Retract S A X T B Y)
    (w : KSReduced.realized k a r G) (j : ℤ)
    (h : ∀ i, i ≠ j → ∀ p, KSCrop.solved T B Y p i) : concentrated k a j := by
  obtain ⟨e,q,_⟩ := w
  let := q
  intro i t
  exact transport (KSEscape.globalMap k a (r.stage e a) r e) i
    (sections _ _ i (h i t))

open KSNetwork (Nodes regular)
open KSDetection (root west center east endStage)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {s t : Fin 6} {U : Nodes L M N}

def five (n : regular s t U) :=
  concentrated s (root n) 2 ∧
    (∀ i, concentrated s (west n i) 1) ∧
    (∀ i, concentrated s (center n i) 0) ∧
    (∀ i, concentrated s (east n i) 1) ∧
    concentrated s (endStage n) 2

end
end KSVanishing