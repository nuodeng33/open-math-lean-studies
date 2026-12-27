import PointDetect481
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Ordinary integral cohomology, local supports, and a test for maps from the
top relative group of a filtered pair. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits Set
noncomputable section

abbrev intOp := Opposite.op (ModuleCat.of ℤ ℤ)
variable {X : Type} [TopologicalSpace X]

abbrev relInt (D : Set X) (n : ℕ) : ModuleCat.{0} ℤ :=
  Opposite.unop ((TopPair.ofSubset (X := TopCat.of X) D).singularHomology intOp n)

def extendAt (D : Set X) (n : ℕ) (x : X) (hx : x ∉ D) :
    relInt {x}ᶜ n ⟶ relInt D n :=
  (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := D) (B' := {x}ᶜ)
      (fun y hy he => hx ((show y = x from he) ▸ hy))) intOp n).unop

variable [T1Space X] {D : Set X} {n : ℕ} {Y T : ℕ → Set X}

theorem by_points (h : Filtration481 D n Y T)
    {M : ModuleCat.{0} ℤ} (f g : relInt D n ⟶ M)
    (test : ∀ x ∈ T n, ∀ hx : x ∉ D, extendAt D n x hx ≫ f = extendAt D n x hx ≫ g) :
    f = g := by
  apply Quiver.Hom.op_inj
  refine top_point_detect intOp h (f := f.op) (g := g.op) ?_
  intro x ht hx
  apply Quiver.Hom.unop_inj
  exact test x ht (fun e => hx e rfl)

theorem all_in_range (h : Filtration481 D n Y T)
    {M N : ModuleCat.{0} ℤ} (f : relInt D n ⟶ M) (s : N ⟶ M)
    (test : ∀ x ∈ T n, ∀ hx : x ∉ D, ∀ u, f (extendAt D n x hx u) ∈ LinearMap.range s.hom) :
    ∀ v, f v ∈ LinearMap.range s.hom := by
  have he : f ≫ cokernel.π s = 0 := by
    apply by_points h
    intro x ht hx
    ext u
    obtain ⟨w, hw⟩ := test x ht hx u
    have hπ : cokernel.π s (s w) = 0 := by
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cokernel.condition s)) w
    change cokernel.π s (f (extendAt D n x hx u)) = 0
    rw [← hw]
    exact hπ
  intro v
  rw [(ShortComplex.exact_cokernel s).moduleCat_range_eq_ker]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) v

#print axioms relInt
#print axioms extendAt
#print axioms by_points
#print axioms all_in_range
end
end MultiplicationBudget.DropUnion.Twisted481
