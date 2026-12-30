import KSFullHeldKoszul

namespace KSActiveChart
open CategoryTheory KSRegular KSRealign KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSLevel (Weight)
open KSKoszul (Box Both)
open KSUniform (labels both)
open KSDeflate (onePlain doublePlain)
open KSSingle (move moveRegular)
open scoped KSSite KSProbe
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N} {F : KSTranslate.Transport M}
    {p : V} {P : Object p}

def records (P : Object p) (S : Model M) (A : Weight M) (X : V → M →+ M) :=
  ∃ u : KSSections.Complex S A X, Nonempty (HomotopyEquiv P (stalk u p))

theorem refine (h : records P S A X) (r : KSPartial.Retract p S A X T B Y) :
    records P T B Y := by
  obtain ⟨u,⟨e⟩⟩ := h
  exact ⟨r.ordinary u,⟨e.trans (KSPartial.actual u r)⟩⟩

theorem moved (τ : KSTurning.Twist) (k : Fin 6) (p : V) (a : stable S) (b : stable T)
    (x : KSDown.Stage S A X F) (r : KSDeflate.Retract S A X T B Y) :
    records ((KSConductor.mapped k p).obj (KSSite.object k (stage τ a x)))
      T B (Y ∘ τ.axis.f) := by
  let u := stage τ a x
  let d := contract τ a b r
  exact ⟨d.ordinary u.space,⟨(HomotopyEquiv.ofIso (KSConductor.identify k p u).symm).trans
    (KSEscape.equivalence u.space _ p d)⟩⟩

def after (a b : KSLocale.Axes) : KSLocale.Axes where
  f := a.f ∘ b.f
  g := b.g ∘ a.g
  forward := a.forward.comp b.forward
  reverse := b.reverse.comp a.reverse
  fg x := by simp only [Function.comp_apply,b.fg,a.fg]
  gf x := by simp only [Function.comp_apply,a.gf,b.gf]

end
end KSActiveChart