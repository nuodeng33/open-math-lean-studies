import KSFullPointUpperGuarantee

namespace KSEraseSources
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits KSFragment
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I : Type} [Fintype I] {X : C} (R : Pieces X I) (U : Finset I)

def total : X ⟶ X := ∑ u∈U, R.projector u

def keep : X ⟶ X := 𝟙 X - total R U

theorem same (i : I) : R.put i ≫ R.projector i=R.put i := by
  rw [Pieces.projector,←Category.assoc,R.same,Category.id_comp]

theorem other (i j : I) (e : i≠j) : R.put i ≫ R.projector j=0 := by
  rw [Pieces.projector,←Category.assoc,R.other i j e,zero_comp]

theorem killed (i : I) (t : i ∈ U) : R.put i ≫ keep R U=0 := by
  rw [keep,comp_sub,Category.comp_id,total,comp_sum,Finset.sum_eq_single_of_mem i t]
  · rw [same,sub_self]
  exact fun j _ e => other R i j (Ne.symm e)

theorem retained (i : I) (t : i ∉ U) : R.put i ≫ keep R U=R.put i := by
  rw [keep,comp_sub,Category.comp_id,total,comp_sum]
  rw [Finset.sum_eq_zero,sub_zero]
  intro j h
  exact other R i j (fun e => t (e.symm ▸ h))

universe u' v'
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive]

theorem invisible (h : ∀ i ∈ U, IsZero (F.obj (R.part i))) : F.map (total R U)=0 := by
  rw [total,Functor.map_sum]
  refine Finset.sum_eq_zero fun i e => ?_
  rw [Pieces.projector,Functor.map_comp,(h i e).eq_of_src (F.map (R.put i)) 0,comp_zero]

theorem unchanged (h : ∀ i ∈ U, IsZero (F.obj (R.part i))) {Y : C} (f : X ⟶ Y) :
    F.map f=F.map (keep R U ≫ f) := by
  rw [Functor.map_comp,keep,Functor.map_sub,CategoryTheory.Functor.map_id,
    invisible R U F h,sub_zero,Category.id_comp]

end
end KSEraseSources