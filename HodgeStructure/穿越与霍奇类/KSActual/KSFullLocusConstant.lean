import KSFullLocusNeighbourhood

namespace KSLocus
open Filter Topology KSLocale KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (onSheet labels both)
variable {J M : Type} [AddCommGroup M] [Module ℂ M]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {p : V} {i : ℤ}

open CategoryTheory
theorem visible (u : KSSections.Complex S A X) {x : M} (h : x ∈ A i)
    (e : ∀ z, X z x=0) (t : ¬∃ y, X p y=x) : ¬(KSJet.stalk u p).ExactAt i := by
  intro w
  rw [HomologicalComplex.exactAt_iff' (KSJet.stalk u p) (i-1) i (i+1)
    (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at w
  change ∀ y : piece p S A i, ((KSJet.stalk u p).d i (i+1)) y = 0 →
    ∃ z : piece p S A (i-1), ((KSJet.stalk u p).d (i-1) i) z = y at w
  rw [KSJet.derivative u p (show i+1=i+1 from rfl),KSJet.derivative u p (show i-1+1=i by omega)] at w
  let r := constant p S (⟨x,h⟩ : A i)
  have m : send (KSSections.moves u) (show i+1=i+1 from rfl) p r=0 := by
    unfold r constant
    rw [sent]
    change _=mk (allConst p S (0:A (i+1)))
    exact KSPin.eq.mpr (Eventually.of_forall e)
  obtain ⟨y,s⟩ := w r m
  change send (KSSections.moves u) (show i-1+1=i by omega) p y=r at s
  exact t ⟨value y,(valSend _ _ _).symm.trans ((congrArg value s).trans (valConst _))⟩

end
end KSLocus