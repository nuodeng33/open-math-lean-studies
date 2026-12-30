import KSFullLocalsExpressions

namespace KSLocals
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ nice)
open KSSeed (Period)
open KSPlane (reset)
open KSSingle (move coords)
open KSBlock (residual oneD doubleD defaultD)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {f g : V → ℂ × ℂ}

open KSLevel (Weight)
open KSWeighted (Compatible)

theorem over {u : V → M →+ M} (h : localMap u) :
    localMap (fun z => KSBar.over (u z)) :=
  KSRegular.start (fun t : KSBar.Basis => KSBar.segment t.1 (KSBar.read t))
    (F:=fun _ : KSBar.Basis => u) (fun _ => h)

theorem diff {S : V → KSBar.Complex M} (A : Weight M)
    (a : ∀ z, Compatible A (S z)) (h : localMap (fun z => (S z).d))
    (e : ∀ z, (S z).P = (S 0).P) :
    localMap (fun z => (S z).D) := by
  apply test (fun z => (a z).resolution.moves.scales)
  intro p x
  have u (z : V) : (S z).D x =
      KSBar.over (S z).d x + KSBar.boundary (KSBar.over (S 0).P x) := by
    rw [KSBar.Complex.D,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,e]
  simp_rw [u]
  exact FiniteAt.add ((over h).constant p x) (.constant _)

theorem oneParity (M : Type) [AddCommGroup M] [Module ℂ M] (x y : ℂ × ℂ) :
    (KSShift.one M x).P = (KSShift.one M y).P := rfl

theorem one (b : Bool) (i : Period) :
    localMap (fun z => oneD z b M i) := by
  have o (z : V) := KSSlot.simple (M:=M) (residual z b i)
  exact diff (S:=fun z => KSShift.one M (residual z b i)) _ o
    (test (fun z => (o z).differential.scales) (fun _ x => single (residualTerms b i) x))
    (fun _ => oneParity M _ _)

theorem two (m : Γ) : localMap (fun z => doubleD z m) := by
  have o (z : V) := KSSlot.double (M:=ℂ) (coords false (reset m z)) (coords true (reset m z))
  exact diff (S:=fun z => KSShift.two ℂ (coords false (reset m z)) (coords true (reset m z))) _ o
    (test (fun z => (o z).differential.scales) (fun _ x => pair (resetTerms false m)
      (resetTerms true m) x)) (fun _ => KSBands.pairParity _ _ _ _)

end
end KSLocals