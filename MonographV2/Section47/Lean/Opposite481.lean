import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms

/-! Integral cochains as chains with coefficients in the opposite category.
The image comparison works in every degree. Vanishing one degree higher
makes the comparison surjective. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section

variable {A B : ChainComplex (ModuleCat.{0} ℤ)ᵒᵖ ℕ}
  (p : A ⟶ B) [Epi p]

theorem relative_short_exact :
    (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
  { exact := ShortComplex.exact_kernel p }

theorem integral_image (k : ℕ) :
    LinearMap.range (homologyMap p k).unop.hom =
      LinearMap.ker (homologyMap (kernel.ι p) k).unop.hom :=
  ((relative_short_exact p).homology_exact₂ k).unop.moduleCat_range_eq_ker

theorem integral_surjective (k : ℕ) (hd : IsZero (B.homology (k+1))) :
    Function.Surjective (homologyMap (kernel.ι p) k).unop.hom := by
  have : Mono (homologyMap (kernel.ι p) k) :=
    ((relative_short_exact p).homology_exact₁ (k+1) k (by simp)).mono_g
      (hd.eq_of_src _ _)
  exact (ModuleCat.epi_iff_surjective (homologyMap (kernel.ι p) k).unop).mp inferInstance

theorem quotient_additive {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (h : Function.Surjective f) :
    Nonempty (N ≃+ (M ⧸ LinearMap.ker f)) :=
  ⟨(LinearMap.quotKerEquivOfSurjective f h).symm.toAddEquiv⟩

theorem integral_cokernel (k : ℕ) (hd : IsZero (B.homology (k+1))) :
    Nonempty (↥(Opposite.unop ((kernel p).homology k) : ModuleCat.{0} ℤ) ≃ₗ[ℤ]
      (↥(Opposite.unop (A.homology k) : ModuleCat.{0} ℤ) ⧸ LinearMap.range (homologyMap p k).unop.hom)) := by
  rw [integral_image p k]
  refine ⟨?_⟩
  apply AddEquiv.toIntLinearEquiv
  exact Classical.choice (quotient_additive _ (integral_surjective p k hd))

#print axioms relative_short_exact
#print axioms integral_image
#print axioms integral_surjective
#print axioms quotient_additive
#print axioms integral_cokernel
end
end MultiplicationBudget.DropUnion.Twisted481
