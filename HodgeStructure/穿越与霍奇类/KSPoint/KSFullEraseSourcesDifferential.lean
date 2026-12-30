import KSFullEraseSourcesProjector

namespace KSEraseSources
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits KSFragment
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I : Type} [Fintype I] {X : C} (R : Pieces X I) (U : Finset I)

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    (f : ShiftedHom X X (1:ℤ))

def erase : ShiftedHom X X (1:ℤ) := keep R U ≫ f

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem silent (i : I) (t : i ∈ U) (j : I) : cell R R (erase R U f) i j=0 := by
  rw [cell,erase,Category.assoc,←Category.assoc,killed R U i t,zero_comp]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem lateral (i : I) (t : i ∉ U) (j : I) :
    cell R R (erase R U f) i j=cell R R f i j := by
  rw [cell,erase,Category.assoc,←Category.assoc,retained R U i t,cell]

def initial := ∀ i ∈ U, ∀ j, cell R R f j i=0

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem noEntry (i : I) (t : ∀ j, cell R R f j i=0) :
    f ≫ (R.projector i)⟦(1:ℤ)⟧'=0 := by
  rw [←Category.id_comp (f ≫ _),←R.full,sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact (recover R R f i j).symm.trans (by rw [t j,zero_comp,comp_zero])

theorem after (h : initial R U f) : f ≫ (keep R U)⟦(1:ℤ)⟧'=f := by
  rw [keep,Functor.map_sub,CategoryTheory.Functor.map_id,comp_sub,Category.comp_id,
    total,Functor.map_sum,comp_sum]
  rw [Finset.sum_eq_zero (fun i e => noEntry R f i (h i e)),sub_zero]

theorem preserves (h : initial R U f) (w : f.comp f (show (1:ℤ)+1=2 by decide)=0) :
    (erase R U f).comp (erase R U f) (show (1:ℤ)+1=2 by decide)=0 := by
  unfold erase ShiftedHom.comp
  unfold ShiftedHom.comp at w
  rw [Functor.map_comp,Category.assoc,Category.assoc ((keep R U)⟦(1:ℤ)⟧'),
    ←Category.assoc f,after R U f h,w,comp_zero]

end
end KSEraseSources