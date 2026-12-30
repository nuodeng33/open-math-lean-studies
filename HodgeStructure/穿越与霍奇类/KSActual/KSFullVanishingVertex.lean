import KSFullVanishingTest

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

def concentrated (k : Fin 6) (a : Stage S A X F) (j : ℤ) :=
  ∀ i : ℤ, i ≠ j → (object k a).ExactAt i

theorem vertex (k : Fin 6) (a : Stage S A X F) (r : Retract S A X T B Y)
    (e : intertwines F G (fun _ => r.π)) (j : ℤ)
    (h : ∀ i, i ≠ j → ∀ p, KSCrop.solved T B Y p i) : concentrated k a j := by
  intro i t
  let q := KSEscape.globalQuasi k a (r.stage e a) r e
  exact transport (KSEscape.globalMap k a (r.stage e a) r e) i (sections _ _ i (h i t))

end
end KSVanishing