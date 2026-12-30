import KSFullPresentNecessity

namespace KSPresent
open CategoryTheory CategoryTheory.Limits Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSSite (Sheaves)
open KSBundle (Bundle geometric)
open KSValuation (atLift)
open KSConvey (Ambient vertex)
open KSProbe (seen inspect)
open scoped KSProbe KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} {k : Fin 6} {p : V}

open KSLocale (across)
open KSSurface (actual)

theorem localize {M J : Type} [AddCommGroup M] [Module ℂ M] {s : KSStratum.Slice J M W}
    {A : KSLevel.Weight M} {i : ℤ} (a : KSSurface.LocalSlot s A i) : staysOut (actual s) :=
  KSSurface.emptyClose a

theorem start (k : Fin 6) : staysOut (KSSurface.base k) := by
  rw [←KSSurface.firstSupport]
  exact localize (KSSurface.bothLocal _)

theorem finish (l r : Fin 6) : staysOut (KSSurface.last l r) := by
  rw [←KSSurface.lastSupport]
  exact localize (KSSurface.bothLocal _)

theorem west (s : Fin 6) (i : Bool) : staysOut (KSSurface.left s i) := by
  rw [←KSSurface.leftSupport s i ℂ]
  exact localize (KSSurface.oneLocal _ _ _)

theorem east (s t : Fin 6) (j : Bool) : staysOut (KSSurface.right s t j) := by
  rw [←KSSurface.rightSupport s t j ℂ]
  exact localize (KSSurface.oneLocal _ _ _)

end
end KSPresent