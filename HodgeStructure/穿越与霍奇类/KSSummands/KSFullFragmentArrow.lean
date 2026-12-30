import KSFullFragmentResolution

namespace KSFragment
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y Z W : C}
variable [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] {a b c : ℤ}
    (R : Pieces X I) (S : Pieces Y J) (T : Pieces Z K) (U : Pieces W L)
    (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b+a=c)

def cell (i : I) (j : J) : ShiftedHom (R.part i) (S.part j) a :=
  R.put i ≫ f ≫ (S.get j)⟦a⟧'

omit [∀ (i : ℤ), (shiftFunctor C i).Additive] in
theorem cellAdd (r : ShiftedHom X Y a) (i : I) (j : J) :
    cell R S (f+r) i j=cell R S f i j+cell R S r i j := by
  rw [cell,cell,cell,add_comp,comp_add]

omit [∀ (i : ℤ), (shiftFunctor C i).Additive] in
theorem cellZero (i : I) (j : J) : cell R S (0:ShiftedHom X Y a) i j=0 := by
  rw [cell,zero_comp,comp_zero]

def sandwich (i : I) (k : K) : (Y ⟶ Y) →+ ShiftedHom (R.part i) (T.part k) c where
  toFun d := R.put i ≫ f ≫ d⟦a⟧' ≫ g⟦a⟧' ≫ (shiftFunctorAdd' C b a c h).inv.app Z ≫
    (T.get k)⟦c⟧'
  map_zero' := by rw [Functor.map_zero,zero_comp,comp_zero,comp_zero]
  map_add' p q := by rw [Functor.map_add,add_comp,comp_add,comp_add]

theorem contribution (i : I) (j : J) (k : K) :
    (cell R S f i j).comp (cell S T g j k) h =
      sandwich R T f g h i k (S.get j ≫ S.put j) := by
  have e : ((T.get k)⟦b⟧')⟦a⟧' ≫ (shiftFunctorAdd' C b a c h).inv.app (T.part k) =
      (shiftFunctorAdd' C b a c h).inv.app Z ≫ (T.get k)⟦c⟧' :=
    (shiftFunctorAdd' C b a c h).inv.naturality (T.get k)
  simp only [cell,ShiftedHom.comp,Functor.map_comp,Category.assoc,e,sandwich,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]

end
end KSFragment