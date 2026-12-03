import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
namespace MF25.EvenAxisMixed

/-- A binomial relation can be stripped to its admissible torsion order
over any specified finite residue field. -/
theorem residue_torsion {K : Type*} [Field K] [Fintype K] (z : K) (hz : z ≠ 0)
    (d : ℕ) (h : z^d=1) : z^(Nat.gcd d (Fintype.card K-1))=1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
    (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one z hz))

/-- An omitted factor coprime to the unit-group order makes no new
units available; this is the group-theoretic step in lattice saturation. -/
theorem omit_coprime {K : Type*} [Field K] [Fintype K] (z : K) (hz : z ≠ 0)
    (m d : ℕ) (h : z^(m*d)=1) (hc : Nat.Coprime m (Fintype.card K-1)) :
    z^d=1 := by
  let y := z^d
  have h₁ : y^m=1 := by simpa [y, ← pow_mul, Nat.mul_comm] using h
  have hy : y ≠ 0 := pow_ne_zero _ hz
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one h₁)
    (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one y hy))

/-- The extremal classes computed by the two complete regenerations have
different parity despite the equality of the affine schemes. -/
theorem parity_of_bounds : 13654 % 2 = 0 ∧ 13411 % 2 = 1 := by decide

#print axioms residue_torsion
#print axioms omit_coprime
theorem no_cubic_root {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hc : Nat.Coprime 3 (Fintype.card K-1)) (x : K) : x^2+x+1 ≠ 0 := by
  intro hx
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  have cube : x^(3*1)=1 := by linear_combination (x-1)*hx
  have one := omit_coprime x hn 3 1 cube hc
  rw [pow_one] at one
  rw [one] at hx
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  have : (1:K)=0 := by linear_combination hx-two
  exact one_ne_zero this

/-- The last two base equations in the open smooth binary component. -/
theorem translation_unit_obstruction {K : Type*} [Field K] [CharP K 2]
    (s e : K) (h₁ : e+s^2=0) (h₂ : e*s+s^2+s+1=0) :
    s=1 := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  have eq : (s+1)^3=0 := by
    linear_combination h₂-s*h₁+2*s*h₁+two*(s^2+s-s*e)
  have hz : s+1=0 := pow_eq_zero eq
  linear_combination hz-two

#print axioms no_cubic_root
#print axioms translation_unit_obstruction

end MF25.EvenAxisMixed
