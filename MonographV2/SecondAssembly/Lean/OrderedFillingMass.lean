import OrderedMassFormula
import OrderedPlaneSection

/-! A filling of either kind would force odd pole mass on one of the
two original pencils. The witnesses include the corresponding enumeration
of the primes in its own integral closure. -/
namespace MultiplicationBudget.DropUnion
open BReflection.Semilinear

theorem filling_forces_odd_mass (hf : FramedBounds ∨ UnframedBounds) :
    (∃ i, Odd (I₁ i)) ∨ (∃ j, Odd (I₂ j)) := by
  by_contra h
  have first : ∀ i, Even (I₁ i) :=
    fun i => Nat.not_odd_iff_even.mp fun hi => h (Or.inl ⟨i, hi⟩)
  have second : ∀ j, Even (I₂ j) :=
    fun j => Nat.not_odd_iff_even.mp fun hj => h (Or.inr ⟨j, hj⟩)
  have e := even_obstruction (real_parity_of_pole_masses first second).1
  exact hf.elim e.1 e.2

#print axioms filling_forces_odd_mass
end MultiplicationBudget.DropUnion
