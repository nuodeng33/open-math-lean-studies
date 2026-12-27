import DropUnion.GrassmannianCore
import TauCeti.AlgebraicTopology.Singular.Relative
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Uncompiled target for Chapter 4, line 481. No group bound is asserted.

An ordered orthonormal basis determines its exterior product by all its
minors. Use the two possible unit products above each original projector.
In the opposite coefficient category the kernel below models the quotient
of cochains on the orientation cover by pullbacks from the base. The
cover comparison, dimension argument and group estimate remain to prove. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits
noncomputable section

abbrev Plane := {P : Mat33 // P ∈ OmegaUnion}

abbrev Plucker := (Fin 8 → Fin 33) → ℝ

def wedge (F : Fin 8 → E32) : Plucker :=
  fun J => Matrix.det (Matrix.of fun i j : Fin 8 => F i (J j))

abbrev SheetSpace :=
  {z : Plane × Plucker //
    ∃ F : Fin 8 → E32, IsFrame8 F ∧ projOfFrame F = z.1.val ∧ wedge F = z.2}

def forgetSheet : TopCat.of SheetSpace ⟶ TopCat.of Plane :=
  TopCat.ofHom ⟨fun z => z.val.1, continuous_fst.comp continuous_subtypeVal⟩

def lowerDrop : Set (TopCat.of Plane) :=
  {P | P.val ∈ DropLocusUnion}

def upperDrop : Set (TopCat.of SheetSpace) := forgetSheet ⁻¹' lowerDrop

def coverMap : TopPair.ofSubset upperDrop ⟶ TopPair.ofSubset lowerDrop :=
  TopPair.ofSubsetMap forgetSheet (fun _ h => h)

abbrev coeff := Opposite.op (ModuleCat.of ℤ ℤ)

def twisted25 : ModuleCat.{0} ℤ :=
  Opposite.unop ((kernel (TopPair.singularChainComplexMap coverMap coeff)).homology 25)

/-- Open goal. -/
def originalBound : Prop :=
  ∃ f : ZMod 2 →+ twisted25, Function.Surjective f

/-- The comparison to establish before computing with ordinary cohomology in degree 25. -/
def pulled25 :=
  (TopPair.singularHomologyMap coverMap coeff 25).unop.hom

abbrev upper25 :=
  Opposite.unop ((TopPair.ofSubset upperDrop).singularHomology coeff 25)

def comparisonGoal : Prop :=
  Nonempty (twisted25 ≃ₗ[ℤ] (upper25 ⧸ LinearMap.range pulled25))

end
end MultiplicationBudget.DropUnion.Twisted481
