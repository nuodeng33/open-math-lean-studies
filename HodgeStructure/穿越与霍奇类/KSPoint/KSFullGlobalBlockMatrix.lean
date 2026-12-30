import KSFullGlobalBlockRefine

namespace KSGlobalBlock
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KSFragment
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y Z W : C}
variable (R : Pieces X I) (S : Pieces Y J)
variable [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] {a : ℤ}
    (T : ∀ i j, ShiftedHom (R.part i) (S.part j) a)

def atom (i : I) (j : J) : ShiftedHom X Y a :=
  R.get i ≫ T i j ≫ (S.put j)⟦a⟧'

def build : ShiftedHom X Y a := ∑ i, ∑ j, atom R S T i j

omit [∀ (i : ℤ), (shiftFunctor C i).Additive] in
theorem diagonal (i : I) (j : J) :
    cell R S (atom R S T i j) i j=T i j := by
  simp only [cell,atom,Category.assoc,←Functor.map_comp,S.same,CategoryTheory.Functor.map_id,
    Category.comp_id]
  rw [←Category.assoc,R.same,Category.id_comp]

omit [∀ (i : ℤ), (shiftFunctor C i).Additive] in
theorem offFirst (i i' : I) (j j' : J) (h : i≠i') :
    cell R S (atom R S T i' j') i j=0 := by
  unfold cell atom
  rw [Category.assoc (R.get _),←Category.assoc (R.put _),R.other i i' h,zero_comp]

theorem offSecond (i : I) (j j' : J) (h : j'≠j) :
    cell R S (atom R S T i j') i j=0 := by
  simp only [cell,atom,Category.assoc,←Functor.map_comp,S.other _ _ h,Functor.map_zero,comp_zero]

theorem observe (i : I) (j : J) : cell R S (build R S T) i j=T i j := by
  have e : cell R S (build R S T) i j =
      ∑ r, ∑ s, cell R S (atom R S T r s) i j := by
    simp only [build,cell,sum_comp,comp_sum]
  rw [e,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · exact diagonal R S T i j
    exact fun s _ h => offSecond R S T i j s h
  intro r _ h
  exact Finset.sum_eq_zero fun s _ => offFirst R S T i r j s (Ne.symm h)

theorem vanish (f : ShiftedHom X Y a) (h : ∀ i j, cell R S f i j=0) : f=0 := by
  rw [←rebuild R S f]
  simp only [h,comp_zero,zero_comp,Finset.sum_const_zero]

end
end KSGlobalBlock