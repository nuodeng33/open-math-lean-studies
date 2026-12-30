import KSFullRawGermSheaf

namespace KSRawDescend
open CategoryTheory Opposite KSOctet KSFlex KSRawGerm
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPatch (W)
open KSPin (R)
open KSStem (coefficient)
variable (b : Bool) (k : Fin 6) (p : V) (y : W) {Ω : Opened}

theorem sameSide (h : place b k p y ∈ Ω)
    (f : functions Ω) (s : R p) (e : value b k p y s=toLocal h f) : atSlice b k p y h f=s := by
  obtain ⟨P,t,g,rfl⟩ := KSStem.scalarExists k s
  rw [atOpen] at e
  obtain ⟨J,m,i,j,u⟩ := TopCat.Presheaf.germ_eq analytic.obj (place b k p y)
    (aroundHere b k p y t) h (fromSide b P g) f e
  have w : cut i.le (fromSide b P g)=cut j.le f := u
  rw [←atSliceRes b k p y m j.le f,←w,atSliceRes]
  rw [fromSide,RingHom.comp_apply,atSliceLive]
  exact KSStem.scalarRestrict k _ _ _

end
end KSRawDescend