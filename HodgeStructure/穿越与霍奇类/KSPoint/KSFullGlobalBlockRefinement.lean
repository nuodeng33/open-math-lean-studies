import KSFullGlobalBlockMatrix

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
    {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, Pieces (R.part i) (M i))
    {N : J → Type} [∀ j, Fintype (N j)] (E : ∀ j, Pieces (S.part j) (N j))

omit [∀ (i : ℤ), (shiftFunctor C i).Additive] in
theorem blocks (f : ShiftedHom X Y a) (i : I) (j : J) (u : M i) (v : N j) :
    cell (refinePieces R D) (refinePieces S E) f ⟨i,u⟩ ⟨j,v⟩ =
      cell (D i) (E j) (cell R S f i j) u v := by
  simp only [refinePieces,cell,up,down,Functor.map_comp,Category.assoc]

theorem identify (T : ∀ i j, ShiftedHom (R.part i) (S.part j) a)
    (i : I) (j : J) (u : M i) (v : N j) :
    cell (refinePieces R D) (refinePieces S E) (build R S T) ⟨i,u⟩ ⟨j,v⟩ =
      cell (D i) (E j) (T i j) u v := by
  rw [blocks,observe]

theorem twice (T : ∀ i j, ShiftedHom (R.part i) (R.part j) (1:ℤ))
    (h : ∀ i k, (∑ j, (T i j).comp (T j k) (show (1:ℤ)+1=2 by decide))=0) :
    (build R R T).comp (build R R T) (show (1:ℤ)+1=2 by decide)=0 := by
  apply vanish R R
  intro i k
  rw [←matrix R R R]
  simp_rw [observe]
  exact h i k

end
end KSGlobalBlock