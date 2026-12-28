module
public import RollingFourier.SecondOrderConverse
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Filter
/-- Both explicit expansions of formula (1), its bounded reciprocal
form and positivity, for the actual unrestricted d(m). -/
theorem chapter5_formula_one_all_forms :
    SecondTerm.Fractional ∧ SecondTerm.TwoTerm ∧
      SecondTerm.BoundedRemainder ∧ ∀ᶠ m : ℕ in atTop, 0 < SecondTerm.deficit m := by
  exact ⟨SecondTerm.fractional_iff_two_term.mpr chapter5_second_term_unconditional.1,
    chapter5_second_term_unconditional⟩
#print axioms chapter5_formula_one_all_forms
end MultiplicationBudget.RollingFourier
