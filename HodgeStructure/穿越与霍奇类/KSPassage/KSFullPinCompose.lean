import KSFullPinTransform

namespace KSPin
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {F : V → M →+ N} {G : V → N →+ P} {a c l : ℤ}
    (u : KSSections.Map S T A B d F) (v : KSSections.Map T U B C a G)
    (e : i+d=j) (m : j+a=l)

include u v in
theorem product (r : d+a=c) : KSSections.Map S U A C c (fun z => (G z).comp (F z)) :=
  ⟨v.regular.comp u.regular,fun z => ((v.graded z).comp (u.graded z)).equal r⟩

theorem sendComp (r : d+a=c) (p : V) :
    (send v m p).comp (send u e p)=send (product u v r) (show i+c=l by omega) p := by
  apply LinearMap.ext
  intro x
  obtain ⟨_,h,rfl⟩ := present x
  rw [LinearMap.comp_apply,sent,sent,sent]

theorem valComp (x : piece p S A i) :
    value (send v m p (send u e p x))=G p (F p (value x)) := by
  rw [valSend,valSend]

theorem vanish (h : ∀ z x, F z x=0) (p : V) : send u e p=0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨_,t,rfl⟩ := present x
  rw [sent]
  change _ = mk (allConst p T (0:B j))
  exact eq.mpr (Eventually.of_forall fun z => h z _)

theorem compositeZero (h : ∀ z x, G z (F z x)=0) (p : V) :
    (send v m p).comp (send u e p)=0 := by
  rw [sendComp u v e m rfl]
  exact vanish _ _ h p

end
end KSPin