import KSFullEscapeGlobal

namespace KSReduced
open CategoryTheory KSDeflate KSDown KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model)
open KSTranslate (Transport intertwines)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

variable (k : Fin 6) {F : Transport M} {G : Transport N}
    (a : Stage S A X F)
    (r : Retract S A X T B Y)

def realized (G : Transport N) :=
  ∃ e : intertwines F G (fun _ => r.π),
    QuasiIso (KSEscape.globalMap k a (r.stage e a) r e) ∧
    (Nonempty (DerivedCategory.Q.obj (object k a) ≅ DerivedCategory.Q.obj (object k (r.stage e a))))

theorem isomorphism (e : intertwines F G (fun _ => r.π)) : realized k a r G := by
  exact ⟨e,KSEscape.globalQuasi k a _ r e,⟨KSEscape.iso k a _ r e⟩⟩

end
end KSReduced