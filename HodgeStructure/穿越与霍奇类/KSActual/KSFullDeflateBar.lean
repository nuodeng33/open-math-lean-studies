import KSFullDeflateAction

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

open KSBar (augmentation unit)
open KSWeighted (group Compatible)
variable (A : Weight M) (L : V → KSBar.Complex M)

omit [Module ℂ M] in
theorem coneAt (z : V) (q : ∀ z, (L z).P=(L 0).P) : (L 0).cone=(L z).cone := by
  rw [KSBar.Complex.cone,KSBar.Complex.cone,q z]

def bar (h : ∀ z, Compatible A (L z)) (q : ∀ z, (L z).P=(L 0).P) :
    Retract (simple (KSBar.Group M)) (group A) (fun z => (L z).D)
      (simple M) A (fun z => (L z).d) where
  π := augmentation
  ι := unit
  H := (L 0).cone
  forward := ⟨KSRegular.fixed _ (KSWeighted.augmentation A).scales,fun _ => KSWeighted.augmentation A⟩
  backward := ⟨KSRegular.fixed _ (KSWeighted.unit A).scales,fun _ => KSWeighted.unit A⟩
  homotopy := ⟨KSRegular.fixed _ (h 0).cone.scales,fun _ => (h 0).cone⟩
  split := KSBar.round
  pro z := (L z).commute
  sec z := (L z).sectionMap
  cone z x := by rw [coneAt L z q];exact (L z).contraction x

omit [Module ℂ M] [Module ℂ N] in
theorem slide (f : M →+ N) (a : Δ) (x : KSBar.Group M) :
    augmentation (KSAction.slide a f x) = f (augmentation x) := by
  have w : augmentation.comp (KSAction.slide a f) = f.comp augmentation := by
    apply KSBar.determine
    intro n b y
    rw [AddMonoidHom.comp_apply,KSAction.onAtom,KSBar.augment,
      AddMonoidHom.comp_apply,KSBar.augment]
    split <;> simp
  exact DFunLike.congr_fun w x

theorem barRetains (F : Transport M) (h : ∀ z, Compatible A (L z))
    (q : ∀ z, (L z).P=(L 0).P) : (bar A L h q).retains (bars F) := by
  intro a z x
  change augmentation (KSAction.slide a (F a z) (unit (augmentation x))) =
    augmentation (KSAction.slide a (F a z) x)
  rw [slide,KSBar.round,slide]

end
end KSDeflate