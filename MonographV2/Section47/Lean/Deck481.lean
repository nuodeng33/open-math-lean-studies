import Trace481
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Changing sheets negates the integral twisted cochain complex. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

theorem relative_trace {P Q : SSetPair.{0}} (p : P ⟶ Q) (s : P ⟶ P) (n : ℕ)
    (hl : Epi ((SSet.chainComplexMap p.left R).f n))
    (hs : Function.Surjective (p.right.app (Opposite.op ⦋n⦌)))
    (hτ : Function.Involutive (s.right.app (Opposite.op ⦋n⦌)))
    (hf : ∀ x y : P.right _⦋n⦌, p.right.app _ x = p.right.app _ y → x = y ∨ x = s.right.app _ y) :
    ∃ w : (Q.chainComplex R).X n ⟶ (P.chainComplex R).X n,
      (SSetPair.chainComplexMap p R).f n ≫ w =
        𝟙 _ + (SSetPair.chainComplexMap s R).f n := by
  refine desc_swap ((SSet.chainComplexMap P.hom R).f n) ((SSet.chainComplexMap Q.hom R).f n)
    ((SSet.chainComplexMap p.left R).f n) ((SSet.chainComplexMap p.right R).f n)
    ((P.chainComplexπ R).f n) ((Q.chainComplexπ R).f n) ((SSetPair.chainComplexMap p R).f n)
    ((SSet.chainComplexMap s.right R).f n) ((SSetPair.chainComplexMap s R).f n)
    (P.chainComplex_condition_f R n) (Q.chainComplex_condition_f R n)
    (Q.isColimitCokernelCoforkChainComplexX R n) ?_ ?_ ?_
    (absolute_trace R p.right s.right n hs hτ hf)
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      SSetPair.chainComplexMap_left_comp_chainComplexMap_hom]
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, SSetPair.chainComplexπ_naturality]
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, SSetPair.chainComplexπ_naturality]

omit [HasCoproducts.{0} C] in
theorem kernel_deck_neg {A B : ChainComplex C ℕ} (p : A ⟶ B) (s : A ⟶ A)
    (hs : ∀ n, ∃ w : B.X n ⟶ A.X n, p.f n ≫ w = 𝟙 _ + s.f n) :
    kernel.ι p ≫ s = -kernel.ι p := by
  apply HomologicalComplex.hom_ext
  intro n
  obtain ⟨w, hw⟩ := hs n
  have he : (kernel.ι p).f n ≫ p.f n = 0 := by
    rw [← HomologicalComplex.comp_f, kernel.condition, HomologicalComplex.zero_f]
  have hh : (kernel.ι p).f n ≫ (𝟙 _ + s.f n) = 0 := by
    rw [← hw, ← Category.assoc, he, zero_comp]
  rw [Preadditive.comp_add, Category.comp_id, add_comm] at hh
  rw [HomologicalComplex.comp_f, HomologicalComplex.neg_f_apply]
  exact eq_neg_of_add_eq_zero_left hh

#print axioms relative_trace
#print axioms kernel_deck_neg
end MultiplicationBudget.DropUnion.Twisted481
