import KSFullSegmentSelection

namespace KSSegment
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSite (Sheaves)
open KSConvey (Ambient)
open KSDeck (V)
open KSProbe (inspect seen)
open scoped KSProbe KSSite
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A B C : Ambient} {s : Fin 6} {p : V}

open Category Preadditive
variable (a : Split A I) (b : Split B J) (c : Split C K) {d e t : ℤ}
    (f : ShiftedHom A B d) (g : ShiftedHom B C e) (w : e+d=t)

theorem per (i : I) (j : J) (l : K) :
    ShiftedHom.comp (part a b f i j) (part b c g j l) w =
      part a c (ShiftedHom.comp f ((b.proj j ≫ b.inc j) ≫ g) w) i l := by
  have v := (shiftFunctorAdd' Ambient e d t w).inv.naturality (c.proj l)
  rw [Functor.comp_map] at v
  simp only [ShiftedHom.comp,part,Functor.map_comp,assoc,v]

theorem aggregate (i : I) (l : K) :
    ∑ j, ShiftedHom.comp (part a b f i j) (part b c g j l) w =
      part a c (ShiftedHom.comp f g w) i l := by
  simp_rw [per a b c f g w]
  unfold part ShiftedHom.comp
  rw [←comp_sum,←sum_comp,←comp_sum,←sum_comp,←Functor.map_sum,←sum_comp,b.full,id_comp]

theorem transportEquality {J' : Type} [Fintype J'] {B' : Ambient} (b' : Split B' J')
    (f' : ShiftedHom A B' d) (g' : ShiftedHom B' C e)
    (h : ShiftedHom.comp f g w=ShiftedHom.comp f' g' w) (i : I) (l : K) :
    ∑ j, ShiftedHom.comp (part a b f i j) (part b c g j l) w =
      ∑ j, ShiftedHom.comp (part a b' f' i j) (part b' c g' j l) w := by
  rw [aggregate,aggregate,h]

end
end KSSegment