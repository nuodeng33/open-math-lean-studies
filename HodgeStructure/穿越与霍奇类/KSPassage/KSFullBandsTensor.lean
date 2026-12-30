import KSFullBandsCap

namespace KSBands
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

open KSUnary (Word)
open KSBar (atom)
variable {S : V → KSBar.Complex M} {T : V → KSBar.Complex N} {W : V → KSBar.Complex R}
    {K : ∀ z, KSModel.Tensor (S z) (T z) (W z)}

open KSSingle (move)
open KSPlane (reset grid Lift)
open KSDeck (Γ)
open KSRecode (focused)

theorem shifted [FiniteDimensional ℂ R] {U : KSDeck.System R} (T : Lift U)
    (H : (grid R).Total) (m : Γ) :
    normal (fun z => KSInflate.read T m (reset m z) H) := by
  refine ⟨fun z => KSInflate.focus _ _ _ _,?_⟩
  intro p d w
  apply tuple
  intro i
  apply tuple
  intro j
  exact ofReg (KSDeck.pre (KSInflate.regular T m H d w i j)
    (KSPlane.shiftAnalytic (-m,0))) _

def single (x : V → Word → Box R) :=
  (∀ z, focused (x z)) ∧ ∀ p w, FiniteAt p (fun z => x z w)

theorem chosen {x : V → Word → Box R} (h : single x) :
    normal (fun z => KSShift.columns (x z)) := by
  refine ⟨fun z => KSRecode.complete _ (h.1 z),?_⟩
  intro p d w
  apply tuple
  intro i
  by_cases m : d=KSUnary.horizontal i
  · simp only [KSShift.columns,KSOperator.sheet,ite_eq_left m]
    exact evaluate (h.2 p w) i
  simp only [KSShift.columns,KSOperator.sheet,ite_eq_right m]
  exact .constant _

variable {g : V → ℂ × ℂ}

theorem leg {K : ∀ z, KSModel.Tensor (S z) (T z) (KSShift.one R (g z))}
    (u : Stable K) {x : V → Word → Box R} (h : single x)
    (l : KSRegular.linear (fun z => KSSplice.leg (K z) (x z))) :
    localMap (fun z => KSSplice.leg (K z) (x z)) :=
  equivalent u (chosen h) 3 l

end
end KSBands