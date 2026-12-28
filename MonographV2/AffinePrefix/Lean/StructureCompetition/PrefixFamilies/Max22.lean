import StructureCompetition.PrefixFamilies.Open22
import StructureCompetition.PrefixFamilies.FiniteUpper

namespace StructureCompetition.PrefixFamilies
/-- Exact maximal open degree; not a density theorem. -/
theorem max_degree_finite_menu_22 (Θ : Set Parameters) (hne : Θ.Nonempty) (hfin : Θ.Finite) :
    IsGreatest {r | hasOpen Θ 2 r} 22 := by
  obtain ⟨θ,hθ⟩ := hne
  exact ⟨fixed_prefix_open22 θ hθ, fun _ h => finite_two_upper hfin (Or.inl h)⟩
#print axioms max_degree_finite_menu_22
end StructureCompetition.PrefixFamilies
