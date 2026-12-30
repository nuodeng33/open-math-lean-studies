import KSFullDeflateAll

namespace KSDeflate
open KSRegular KSDown KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

variable (r : Retract S A X T B Y) {F : Transport M} {G : Transport N}
    (e : intertwines F G (fun _ => r.π))
include e

theorem Retract.retainsOf : r.retains F := by
  intro a z x
  rw [←e a z,←e a z,r.split]

theorem Retract.induced : r.factor F=G := by
  funext a z
  apply AddMonoidHom.ext
  intro x
  change r.π (F a z (r.ι x))=G a z x
  rw [←e a z,r.split]

theorem Retract.stage (u : Stage S A X F) : Stage T B Y G :=
  r.induced e ▸ r.descend u (r.retainsOf e)

omit e [Module ℂ M] in
theorem barIntertwines (F : Transport M) :
    intertwines (bars F) F (fun _ => KSBar.augmentation) :=
  fun a z x => (slide (F a z) a x).symm

omit e [Module ℂ M] [Module ℂ N] in
theorem rebaseCompatible (s t : Fin 6) {l : M →+ N}
    (m : intertwines F G (fun _ => l)) :
    intertwines (rebase s t F) (rebase s t G) (fun _ => l) :=
  KSTranslate.transport s t m

end
end KSDeflate