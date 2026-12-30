import KSFullDeflateData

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

variable (r : Retract S A X T B Y) (F : Transport M)

def Retract.factor : Transport N := fun a z => r.π.comp ((F a z).comp r.ι)

def Retract.retains :=
  ∀ a z x, r.π (F a z (r.ι (r.π x)))=r.π (F a z x)

theorem Retract.projects (u : r.retains F) :
    intertwines F (r.factor F) (fun _ => r.π) := u

variable {F} (u : Stage S A X F) (e : r.retains F)
include u e

theorem Retract.action : Action (r.factor F) := by
  constructor
  · intro z x
    change r.π (F 0 z (r.ι x))=x
    rw [u.equiv.data.start,r.split]
  intro a b z x
  change r.π (F (a+b) z (r.ι x))=r.π (F b (shift a z) (r.ι (r.π (F a z (r.ι x)))))
  rw [u.equiv.data.comp,e]

omit e in
theorem Retract.natural : intertwines (r.factor F) (r.factor F) Y := by
  intro a z x
  change r.π (F a z (r.ι (Y z x)))=Y (shift a z) (r.π (F a z (r.ι x)))
  rw [←r.sec,u.equiv.chain,←r.pro]

theorem Retract.valid : Valid T B Y (r.factor F) :=
  ⟨r.action u e,fun a => r.forward.regular.comp ((u.equiv.hol a).comp r.backward.regular),
    fun a z => ((r.forward.graded z).comp
      ((u.equiv.grade a z).comp (r.backward.graded z))).equal (by decide),
    r.natural u⟩

theorem Retract.descend : Stage T B Y (r.factor F) := by
  refine ⟨r.ordinary u.space,r.valid u e,?_⟩
  intro a z f h
  have t := r.forward.regular.sends (u.slides a z _ (r.backward.regular.sends h))
  exact T.equal t (Filter.Eventually.of_forall fun y => r.split (f (shift a y)))

end
end KSDeflate