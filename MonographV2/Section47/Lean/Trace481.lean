import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.CategoryTheory.Abelian.Basic

/-! A degreewise transfer identity for a two-sheet map of simplicial pairs.
Even over the integers the involution acts by minus one on the quotient. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem desc_swap {U V A B U' V' : C}
    (i : U ⟶ A) (j : V ⟶ B) (l : U ⟶ V) [Epi l] (p : A ⟶ B)
    (a : A ⟶ U') [Epi a] (b : B ⟶ V') (r : U' ⟶ V')
    (d : A ⟶ A) (d' : U' ⟶ U')
    (hi : i ≫ a = 0) (hj : j ≫ b = 0)
    (hc : IsColimit (CokernelCofork.ofπ b hj))
    (left : i ≫ p = l ≫ j)
    (right : p ≫ b = a ≫ r)
    (equiv : d ≫ a = a ≫ d')
    (sum : ∃ t : B ⟶ A, p ≫ t = 𝟙 A + d) :
    ∃ w : V' ⟶ U', r ≫ w = 𝟙 U' + d' := by
  obtain ⟨t, ht⟩ := sum
  have he : p ≫ t ≫ a = a ≫ (𝟙 U' + d') := by
    rw [← Category.assoc, ht, Preadditive.add_comp, Category.id_comp,
      Preadditive.comp_add, Category.comp_id, equiv]
  have h : j ≫ (t ≫ a) = 0 := by
    rw [← cancel_epi l, ← Category.assoc, ← left, Category.assoc, he,
      ← Category.assoc, hi, zero_comp, comp_zero]
  obtain ⟨w, hw⟩ := CokernelCofork.IsColimit.desc' hc (t ≫ a) h
  change b ≫ w = t ≫ a at hw
  refine ⟨w, ?_⟩
  rw [← cancel_epi a, ← Category.assoc, ← right, Category.assoc, hw, he]

variable [HasCoproducts.{0} C] (R : C)

theorem absolute_trace {A B : SSet.{0}} (p : A ⟶ B) (s : A ⟶ A) (n : ℕ)
    (hs : Function.Surjective (p.app (Opposite.op ⦋n⦌)))
    (hτ : Function.Involutive (s.app (Opposite.op ⦋n⦌)))
    (hf : ∀ x y : A _⦋n⦌, p.app _ x = p.app _ y → x = y ∨ x = s.app _ y) :
    ∃ t : (B.chainComplex R).X n ⟶ (A.chainComplex R).X n,
      (SSet.chainComplexMap p R).f n ≫ t =
        𝟙 _ + (SSet.chainComplexMap s R).f n := by
  choose g hg using hs
  let tr (b : B _⦋n⦌) : R ⟶ (A.chainComplex R).X n :=
    A.ιChainComplex (g b) + A.ιChainComplex (s.app _ (g b))
  refine ⟨Sigma.desc (f := fun _ : B _⦋n⦌ => R) tr, ?_⟩
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ι_chainComplexMap_f_assoc, Preadditive.comp_add, Category.comp_id,
    SSet.ι_chainComplexMap_f]
  exact (Sigma.ι_comp_desc (f := fun _ : B _⦋n⦌ => R) tr (p.app _ x)).trans (by
    unfold tr
    rcases hf (g (p.app _ x)) x (hg _) with h|h
    · rw [h]
    · rw [h, hτ x, add_comm])

#print axioms desc_swap
#print axioms absolute_trace
end MultiplicationBudget.DropUnion.Twisted481
