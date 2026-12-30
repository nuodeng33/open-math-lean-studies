import KSFullTranslateRebase

namespace KSTranslate
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Δ shift)
open KSLevel (Weight Hom)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {I : Type} [AddCommGroup I]

open KSSingle (move transfer mark coords)
open KSSeed (Period)
open KSPlane (Lift sector reset)
open KSBlock (stage singleBar label doubleD oneD defaultD)
open KSKoszul (Box Both)
open KSFrame (atBox)
open KSAction (slide)
variable (a : Δ) (z : V) (b : Bool)

variable (s t r : Fin 6)

omit [Module ℂ M] in
theorem identical (F : Transport M) : rebase s s F = F := by
  funext u y
  rw [rebase,KSSingle.self,KSRecode.same]
  rfl

omit [Module ℂ M] in
theorem iterated (F : Transport M) :
    rebase s t (rebase t r F) = rebase s r F := by
  funext u y
  have e : transfer t r (transfer s t u) = transfer s r u :=
    DFunLike.congr_fun (KSRecode.cycle s t r) u
  rw [rebase,rebase,rebase,e,KSRecode.atlas]

omit [Module ℂ M] [Module ℂ N] in
theorem transport {F : Transport M} {G : Transport N} {f : V → M →+ N}
    (h : intertwines F G f) :
    intertwines (rebase s t F) (rebase s t G) (f ∘ move s t) := by
  intro v y x
  rw [Function.comp_apply,Function.comp_apply,rebase,rebase,KSSingle.transferAction]
  exact h _ _ _

omit [Module ℂ M] [Module ℂ N] in
theorem transferAt {F : Transport M} {G : Transport N} {f : M →+ N}
    (h : ∀ a z x, G (transfer s t a) (move s t z) (f x)=f (F a z x)) :
    intertwines F (rebase s t G) (fun _ => f) := h

omit [Module ℂ M] [Module ℂ N] in
theorem returnAt {F : Transport M} {G : Transport N} {f : M →+ N}
    (h : ∀ a z x, G (transfer r t a) (move r t z) (f x)=f (F a z x)) :
    intertwines (rebase s r F) (rebase s t G) (fun _ => f) := by
  rw [←iterated s r t G]
  exact transport s r (transferAt r t h)

end
end KSTranslate