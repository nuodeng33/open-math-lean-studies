import KSFullJointCutsApplied

namespace KSGlobalBlock
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KSFragment
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y Z W : C}
variable (R : Pieces X I) (S : Pieces Y J)

variable {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, Pieces (R.part i) (M i))

abbrev fine (x : Σ i, M i) := (D x.1).part x.2
def down (x : Σ i, M i) : X ⟶ fine R D x := R.get x.1 ≫ (D x.1).get x.2
def up (x : Σ i, M i) : fine R D x ⟶ X := (D x.1).put x.2 ≫ R.put x.1

theorem same (x : Σ i, M i) : up R D x ≫ down R D x=𝟙 _ := by
  rw [up,down,Category.assoc,←Category.assoc (R.put _),R.same,Category.id_comp,
    Pieces.same]

theorem separate (x y : Σ i, M i) (e : x ≠ y) : up R D x ≫ down R D y=0 := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change ((D i).put u ≫ R.put i) ≫ R.get j ≫ (D j).get v=0
  rw [Category.assoc,←Category.assoc (R.put i)]
  by_cases h : i=j
  · subst j
    have t : u≠v := fun s => e (congrArg (Sigma.mk i) s)
    rw [R.same,Category.id_comp,(D i).other u v t]
  rw [R.other i j h,zero_comp,comp_zero]

theorem total : ∑ x, down R D x ≫ up R D x=𝟙 X := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ R.full
  apply Finset.sum_congr rfl
  intro i _
  have a : ∀ j, down R D ⟨i,j⟩ ≫ up R D ⟨i,j⟩ =
      R.get i ≫ (D i).projector j ≫ R.put i := by
    intro j
    simp only [down,up,Pieces.projector,Category.assoc]
  simp_rw [a,←comp_sum,←sum_comp,(D i).complete,Category.id_comp]

def refinePieces : Pieces X (Σ i, M i) where
  part := fine R D
  put := up R D
  get := down R D
  same := same R D
  other := separate R D
  full := total R D

end
end KSGlobalBlock