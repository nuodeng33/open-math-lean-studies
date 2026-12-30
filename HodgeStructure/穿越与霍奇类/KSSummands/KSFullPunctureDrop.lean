import KSFullPieceMapsPieces

namespace KSPuncture
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSAperture
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {A B : C} (f : A ⟶ B)

theorem reflects (h : F.map f=0) : IsIso (F.map (cokernel.π f)) := by
  let := cokernel.π_of_zero h
  rw [←π_comp_cokernelComparison]
  infer_instance

theorem kills (h : IsIso (F.map f)) : IsZero (F.obj (cokernel f)) := by
  have t : Epi (F.map (cokernel.π f)) := by
    rw [←π_comp_cokernelComparison]
    infer_instance
  have a : F.map (cokernel.π f)=0 := by
    rw [←cancel_epi (F.map f),←Functor.map_comp,cokernel.condition,Functor.map_zero,comp_zero]
  rw [IsZero.iff_id_eq_zero,←cancel_epi (F.map (cokernel.π f)),Category.comp_id,comp_zero,a]

theorem allZero (K : CochainComplex C ℤ) (h : ∀ i, IsZero (K.X i)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext i
  exact (h i).eq_of_src _ _

theorem atIndex {K : CochainComplex C ℤ} (h : IsZero K) (i : ℤ) : IsZero (K.X i) :=
  (HomologicalComplex.eval C (.up ℤ) i).map_isZero h

end
end KSPuncture