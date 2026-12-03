import Mathlib.Tactic

namespace MF25.BalancedBinomialMoments

variable {K : Type*} [Field K] [CharZero K]

/-- The circuit's fifth coefficient is fixed by its two lower moments. -/
theorem circuit_moments (A B : K) :
    let moment2 := fun x : K => -2*x
    let moment3 := fun y : K => -3*y
    let moment5 := fun x y z : K => 5*(x*y-z)
    4*moment5 A B (5*A*B/2) = -5*moment2 A*moment3 B ∧
    2*moment5 (-A/2) (-B/2) (-A*B/2) = 5*moment2 (-A/2)*moment3 (-B/2) ∧
    2*moment5 (A/2) (B/2) (A*B) = -5*moment2 (A/2)*moment3 (B/2) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- In the primitive 30-gon, both rows and columns must vary. For a sum
of a row value and a column value in [-1,1], the three nonconstant row
values cannot add to 0 modulo 3. -/
theorem three_rows_nonzero_mod_three (a : Fin 3 → ℤ) (b : Fin 5 → ℤ)
    (bounded : ∀ i j, -1 ≤ a i+b j ∧ a i+b j ≤ 1)
    (cols : ∃ k l, b k < b l)
    (rows : a 0 ≠ a 1 ∨ a 1 ≠ a 2) :
    ¬ (3 : ℤ) ∣ a 0+a 1+a 2 := by
  obtain ⟨k, l, hkl⟩ := cols
  have diam (i j : Fin 3) : a i - a j ≤ 1 := by
    have hi := (bounded i l).2
    have hj := (bounded j k).1
    omega
  rintro ⟨z,hz⟩
  have h01 := diam 0 1
  have h02 := diam 0 2
  have h10 := diam 1 0
  have h12 := diam 1 2
  have h20 := diam 2 0
  have h21 := diam 2 1
  omega

omit [CharZero K] in
/-- An off-centre circle carrying all roots of a monic polynomial with
the indicated gap must pass through the origin. Here R is radius squared;
the adjacent mirrored coefficients give the two hypotheses. -/
theorem circle_radius (a abar r u z : K)
    (hz : z ≠ 0) (h₁ : a*z=r*u) (h₂ : z=abar*u) : r=a*abar := by
  have hu : u ≠ 0 := by intro h; rw [h,mul_zero] at h₂; exact hz h₂
  apply mul_right_cancel₀ hu
  calc
    r*u = a*z := h₁.symm
    _ = (a*abar)*u := by rw [h₂]; ring

#print axioms circuit_moments
#print axioms three_rows_nonzero_mod_three
#print axioms circle_radius
end MF25.BalancedBinomialMoments
