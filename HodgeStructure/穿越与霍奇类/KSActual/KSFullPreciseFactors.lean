import KSFullPreciseFibre

namespace KSPrecise
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSConvey (Ambient)
open KSProbe (seen inspect)
open scoped KSProbe KSSite
variable (s : Fin 6) (p : V) {X Y Z : Ambient}

theorem factors (f : ShiftedHom X Y 1) (g : ShiftedHom Y Z 1)
    (h : seen s p (ShiftedHom.comp f g (show (1:ℤ)+1=2 by decide))) :
    seen s p f ∧ seen s p g := by
  let F := inspect s p
  have w (b : F.map g=0) : F.map (g⟦(1:ℤ)⟧')=0 := by
    have a := (F.commShiftIso (1:ℤ)).hom.naturality g
    rw [Functor.comp_map,Functor.comp_map,b,Functor.map_zero,CategoryTheory.Limits.comp_zero] at a
    rw [←cancel_mono ((F.commShiftIso (1:ℤ)).hom.app _),a,CategoryTheory.Limits.zero_comp]
  unfold seen ShiftedHom.comp at h
  rw [Functor.map_comp,Functor.map_comp] at h
  exact ⟨fun t => h (by rw [t,CategoryTheory.Limits.zero_comp]),
    fun t => h (by rw [w t,CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero])⟩

end
end KSPrecise