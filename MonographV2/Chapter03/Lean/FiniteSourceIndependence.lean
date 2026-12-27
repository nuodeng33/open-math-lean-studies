import ActualPencilEmbedding
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 500000

/-- Any finite normalized source point reducing onto generic target labels
has algebraically independent source residues. Hence no nonzero source
polynomial can vanish there; all τ-adic denominators are invertible. -/
theorem special_reduction_injective {E:Type} [Field E] [Algebra ℚ E]
    (f:Fin 31→PolySource) (r:P31→ₐ[ℚ]E)
    (h:Function.Injective (r.toRingHom.comp (familySpecial f))) :
    Function.Injective r := by
  let x : Fin 31→E := r ∘ MvPolynomial.X
  have H : MvPolynomial.aeval x=r := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ _
  let g : Fin 31→P31 := fun i=>(f i).eval 0
  have hg : AlgebraicIndependent ℚ (fun i=>MvPolynomial.aeval x (g i)) := by
    apply algebraicIndependent_iff_injective_aeval.2
    rw [H,←MvPolynomial.comp_aeval]
    exact h
  have hi := preimage_independent x g hg
  rw [←H]
  exact algebraicIndependent_iff_injective_aeval.1 hi

#print axioms special_reduction_injective
end
end MultiplicationBudget.BReflection.Semilinear
