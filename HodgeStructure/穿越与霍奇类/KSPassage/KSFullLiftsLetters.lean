import KSFullBandsStable

namespace KSLifts
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSingle (coords mark move)
open KSPlane (reset Lift)
open KSUnary (Word)
open KSSeed (Period)
open KSBands (single)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
variable (s t : Fin 6) (b c : Bool)

variable [FiniteDimensional ℂ M] {U : KSDeck.System M} (T : Lift U)
    {u : V → M} (a : KSSingle.Lifted c T u)

theorem displayed (h : KSArrow.slotAt s b = KSArrow.slotAt t c) (m : Γ) :
    single (fun z => KSPush.single T m (reset m z) s t b c a) := by
  refine ⟨fun z => (KSShift.physical T _ _ _ _ h a m (reset m z)).1,?_⟩
  intro p w
  apply tuple
  intro i
  simp only [KSPush.single,KSPlane.sectorReset]
  exact ofReg (KSDeck.pre (KSDeck.analytic _) (KSSingle.moveRegular s t)) _

omit [FiniteDimensional ℂ M] in
theorem after {u : V → Word → Box M} (L : M →ₗ[ℂ] N) (h : single u) :
    single (fun z w i => L (u z w i)) :=
  ⟨fun z => KSRecode.post _ L (h.1 z),
    fun p w => (h.2 p w).linear (KSHomotopy.once L)⟩

end
end KSLifts