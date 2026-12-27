import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.AlgebraicTopology.Singular.Relative

/-! Surjectivity on all singular simplices implies an epimorphism on relative
singular chains. This works also in the opposite abelian coefficient category. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits Function
open TauCeti.TopCat

theorem lift_simplices {E X : TopCat.{0}} (p : E ⟶ X)
    (hp : IsCoveringMap p) (hs : Surjective p) (n : SimplexCategoryᵒᵖ) :
    Surjective ((TopCat.toSSet.map p).app n) := by
  intro σ
  let u := SimplexCategory.toTopInitialVertex.{0} n.unop
  obtain ⟨z, hz⟩ := hs (simplexMap σ u)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts (simplexMap σ) u z hz
  obtain ⟨τ, hτ⟩ := simplexMap_surjective (X := E) (n := n) F
  refine ⟨τ, simplexMap_injective ?_⟩
  rw [simplexMap_app, hτ]
  exact ContinuousMap.ext fun v => congrFun hF v

universe a b
variable {A : Type a} [Category.{b} A] [HasCoproducts.{0} A] [Abelian A] (R : A)

theorem epi_singular_lifts {E X : TopCat.{0}} (p : E ⟶ X)
    (hp : IsCoveringMap p) (hs : Surjective p) :
    Epi (SSet.chainComplexMap (TopCat.toSSet.map p) R) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  constructor
  intro T f g hfg
  apply SSet.chainComplex_hom_ext
  intro σ
  obtain ⟨τ, rfl⟩ := lift_simplices p hp hs _ σ
  rw [← SSet.ι_chainComplexMap_f_assoc, ← SSet.ι_chainComplexMap_f_assoc, hfg]

theorem epi_relative_lifts {E X : TopCat.{0}} (p : E ⟶ X)
    (hp : IsCoveringMap p) (hs : Surjective p)
    {D' : Set E} {D : Set X} (hD : Set.MapsTo p D' D) :
    Epi (TopPair.singularChainComplexMap (TopPair.ofSubsetMap p hD) R) := by
  have := epi_singular_lifts R p hp hs
  have hπ : Epi ((TopPair.ofSubset D).singularChainComplexπ R) :=
    inferInstanceAs (Epi ((TopPair.toSSetPair.obj (TopPair.ofSubset D)).chainComplexπ R))
  have e := (epi_comp_iff_of_epi (SSet.chainComplexMap (TopCat.toSSet.map p) R)
    ((TopPair.ofSubset D).singularChainComplexπ R)).mpr hπ
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ e
    (TopPair.singularChainComplexπ_ofSubsetMap_naturality p hD R).symm

#print axioms lift_simplices
#print axioms epi_singular_lifts
#print axioms epi_relative_lifts
end MultiplicationBudget.DropUnion.Twisted481
