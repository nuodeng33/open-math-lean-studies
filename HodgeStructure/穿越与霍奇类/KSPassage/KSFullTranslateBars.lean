import KSFullTranslateCochains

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

open KSBar (segment)
open KSAction (slide)

variable (F : Transport M) (A : Weight M)

def bars : Transport (KSBar.Group M) := fun a z => slide a (F a z)

omit [Module ℂ M] in
theorem barAction (e : Action F) : Action (bars F) := by
  constructor
  · intro z x
    have u : F 0 z = AddMonoidHom.id _ := AddMonoidHom.ext (e.start z)
    rw [bars,u,KSAction.slideZero]
    rfl
  intro a b z x
  have q : F (a+b) z = (F b (shift a z)).comp (F a z) :=
    AddMonoidHom.ext (e.comp _ _ _)
  rw [bars,bars,bars,q,←KSAction.slideTwice]
  rfl

theorem bar (h : Acts A F) : Acts (KSWeighted.group A) (bars F) := by
  refine ⟨barAction F h.data,?_,fun a z => KSWeighted.slides a (h.grade a z)⟩
  intro a
  exact KSRegular.start
    (fun t : KSBar.Basis => segment t.1 (KSUnary.addAll (-a) (KSBar.read t)))
    (F:=fun _ => F a) (fun _ => h.hol a)

end
end KSTranslate