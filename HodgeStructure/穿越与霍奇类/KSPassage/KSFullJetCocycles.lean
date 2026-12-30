import KSFullJetOperation

namespace KSJet
open CategoryTheory CochainComplex.HomComplex KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : V → M →+ N} {G : V → N →+ P}
    (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (w : KSSections.Complex U C Z)

variable (a : KSSections.Map S T A B 1 F) (e : ∀ z, KSLane.signed (X z) (Y z) (F z))
    (b : KSSections.Map T U B C 1 G) (m : ∀ z, KSLane.signed (Y z) (Z z) (G z))

include e in
theorem closed (p : V) : δ 1 2 (cochain u v a p)=0 := by
  apply injective u v
  intro i j k
  rw [delta,applied,applied]
  apply LinearMap.ext
  intro x
  obtain ⟨f,h,rfl⟩ := present x
  change _ = (0 : piece p T B j)
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,sent,sent,sent,sent,←added]
  change _ = mk (allConst p T (0:B j))
  exact KSPin.eq.mpr (Filter.Eventually.of_forall fun z => e z (f z))

include e in
def cycle (p : V) : Cocycle (stalk u p) (stalk v p) 1 :=
  Cocycle.mk (cochain u v a p) 2 (by decide) (closed u v a e p)

include e m in
def composite (p : V) : Cocycle (stalk u p) (stalk w p) 2 :=
  (cycle u v a e p).comp (cycle v w b m p) (by decide)

theorem composeAt (p : V) (h : i+2=j) :
    atGrade u w (composite u v w a e b m p) h =
    (send b (show i+1+1=j by omega) p).comp (send a (show i+1=i+1 from rfl) p) :=
  multiplied u v w (cochain u v a p) (cochain v w b p) h

theorem evaluateComposite (h : i+2=j) (x : piece p S A i) :
    value (atGrade u w (composite u v w a e b m p) h x) = G p (F p (value x)) := by
  rw [composeAt,LinearMap.comp_apply,valSend,valSend]

end
end KSJet