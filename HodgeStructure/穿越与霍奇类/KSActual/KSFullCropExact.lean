import KSFullCropLocations
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace KSCrop
open Filter Topology KSRegular KSPin KSLocale
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type} {A : Weight M} {p : V} {i : ℤ}

open CategoryTheory
variable {S : Model M} {D : V → M →+ M} (u : KSSections.Complex S A D)

theorem atDegree (h : solved S A D p i) :
    ∀ x : piece p S A i,
      KSPin.send (KSSections.moves u) (show i+1=i+1 from rfl) p x=0 →
      ∃ y : piece p S A (i-1), KSPin.send (KSSections.moves u)
        (show i-1+1=i by omega) p y=x := by
  intro x
  obtain ⟨f,t,rfl⟩ := present x
  rw [sent]
  intro m
  have e : ∀ᶠ z in 𝓝 p, D z (f z)=0 :=
    KSPin.eq.mp (show _=mk (allConst p S (0:A (i+1))) from m)
  obtain ⟨y,r,s⟩ := h f t e
  exact ⟨mk r,(sent _ _ _).trans (KSPin.eq.mpr s)⟩

theorem exactAt (h : solved S A D p i) : (KSJet.stalk u p).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' (KSJet.stalk u p) (i-1) i (i+1)
    (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  change ∀ x : piece p S A i, ((KSJet.stalk u p).d i (i+1)) x = 0 →
    ∃ y : piece p S A (i-1), ((KSJet.stalk u p).d (i-1) i) y = x
  rw [KSJet.derivative u p (show i+1=i+1 from rfl),KSJet.derivative u p (show i-1+1=i by omega)]
  exact atDegree u h

end
end KSCrop