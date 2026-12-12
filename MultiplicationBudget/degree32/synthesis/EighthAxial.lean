import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Lattice

namespace MF25.EighthAxial

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- An invertible linearization preserves divisibility by any scalar. -/
theorem linear_divisibility [DecidableEq ι] (J : Matrix ι ι R) (hJ : IsUnit J.det)
    (x b : ι → R) (s : R) (he : J *ᵥ x = s • b) :
    ∃ y : ι → R, x = s • y := by
  refine ⟨J⁻¹ *ᵥ b, ?_⟩
  rw [← mulVec_smul, ← he, mulVec_mulVec, J.nonsing_inv_mul hJ, one_mulVec]

/-- A proper ideal cannot contain the negative of a unit. -/
theorem unit_perturbation [IsDomain R] (I : Ideal R) (hI : I ≠ ⊤)
    (s u z : R) (hs : s ≠ 0) (hu : IsUnit u) (hz : z ∈ I) :
    s * (u + z) ≠ 0 := by
  apply mul_ne_zero hs
  intro h
  have hum : u ∈ I := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact I.neg_mem hz
  exact hI (I.eq_top_of_isUnit_mem hum hu)

/-- No symmetry assumption on A is needed for quadratic divisibility. -/
theorem quadratic_divisibility (A : Matrix ι ι R) (x y : ι → R) (s : R)
    (hx : x = s • y) : s ^ 2 ∣ dotProduct x (A *ᵥ x) := by
  refine ⟨dotProduct y (A *ᵥ y), ?_⟩
  rw [hx, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    sq, mul_assoc]

#print axioms linear_divisibility
#print axioms unit_perturbation
#print axioms quadratic_divisibility

end MF25.EighthAxial
