import StructureCompetition.PrefixFamilies.Targets

/-! The two six-product prefixes and the twelve-product prefix
before any continuation. Coordinates always include the leading row. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

def A (p : ℝ[X]) : Prop :=
  p.natDegree ≤ 10 ∧ p.coeff 4 = -2*p.coeff 6 ∧ p.coeff 5 = 0 ∧ p.coeff 7 = 0

def B (p : ℝ[X]) : Prop :=
  p.natDegree ≤ 10 ∧ p.coeff 3 = 0 ∧ p.coeff 5 = 0 ∧
    p.coeff 7 = p.coeff 8 - p.coeff 9 + p.coeff 10

def S (p : ℝ[X]) : Prop :=
  p.natDegree ≤ 16 ∧ p.coeff 6 = 0 ∧ p.coeff 9 = 0 ∧ p.coeff 11 = 0

def image (P : ℝ[X] → Prop) (r : ℕ) : Set (VectorAt r) :=
  {v | ∃ p : ℝ[X], P p ∧ p.natDegree = r ∧ p ≠ 0 ∧
    ∃ a b : ℝ, a ≠ 0 ∧ vector r (p.comp (C a*X+C b)) = v}

#print axioms A
#print axioms B
#print axioms S
#print axioms image

end
end MF25.OrbitZero
