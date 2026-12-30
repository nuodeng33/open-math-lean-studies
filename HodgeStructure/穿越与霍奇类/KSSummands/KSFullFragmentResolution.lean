import KSFullPartitionEquivalence

namespace KSFragment
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y Z W : C}

/-- A decomposition internal to an additive category. -/
structure Pieces (X : C) (I : Type) [Fintype I] where
  part : I → C
  put : ∀ i, part i ⟶ X
  get : ∀ i, X ⟶ part i
  same : ∀ i, put i ≫ get i=𝟙 _
  other : ∀ i j, i≠j → put i ≫ get j=0
  full : ∑ i, get i ≫ put i=𝟙 X

namespace Pieces

variable (R : Pieces X I)

def projector (i : I) := R.get i ≫ R.put i

theorem idempotent (i : I) : R.projector i ≫ R.projector i = R.projector i := by
  rw [projector,Category.assoc,←Category.assoc (R.put i),R.same,Category.id_comp]

theorem disjoint (i j : I) (e : i≠j) : R.projector i ≫ R.projector j = 0 := by
  rw [projector,projector,Category.assoc,←Category.assoc (R.put i),R.other i j e,
    zero_comp,comp_zero]

theorem complete : ∑ i, R.projector i=𝟙 X := R.full

end Pieces

end
end KSFragment