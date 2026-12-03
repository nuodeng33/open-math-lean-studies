import Mathlib.Tactic

namespace MF25.BalancedSigmaFinite

section
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private theorem multiple_mem (V : Submodule K A) (a x : A)
    (i j : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) (r : A)
    (hr : r = ∑ h ∈ S, c h • (a^h.1 * x^h.2))
    (hmem : ∀ h ∈ S, a^(i+h.1)*x^(j+h.2) ∈ V) :
    (a^i*x^j)*r ∈ V := by
  rw [hr, Finset.mul_sum]
  refine V.sum_mem fun h hh => ?_
  rw [mul_smul_comm]
  have he : (a^i*x^j)*(a^h.1*x^h.2) = a^(i+h.1)*x^(j+h.2) := by
    simp only [pow_add]
    ring
  rw [he]
  exact V.smul_mem _ (hmem h hh)

/-- The native tenth and sixth rows have initial monomials x^3 and a^3
for weights w(a)=4, w(x)=3. Every monomial lies in the span of the 3-by-3
rectangle; the other rows may then cut this finite carrier further. -/
theorem nine_monomials (a x : A) (SX SA : Finset (ℕ × ℕ))
    (cx ca : ℕ × ℕ → K)
    (hx : x^3 = ∑ h ∈ SX, cx h • (a^h.1*x^h.2))
    (ha : a^3 = ∑ h ∈ SA, ca h • (a^h.1*x^h.2))
    (wx : ∀ h ∈ SX, 4*h.1+3*h.2 < 9)
    (wa : ∀ h ∈ SA, 4*h.1+3*h.2 < 12) (i j : ℕ) :
    a^i*x^j ∈ Submodule.span K {y : A | ∃ k < 3, ∃ l < 3, y=a^k*x^l} := by
  let V := Submodule.span K {y : A | ∃ k < 3, ∃ l < 3, y=a^k*x^l}
  change a^i*x^j ∈ V
  suffices H : ∀ n k l : ℕ, 4*k+3*l=n → a^k*x^l ∈ V by exact H _ i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k l hkl
    by_cases h₁ : 3 ≤ k
    · obtain ⟨k',rfl⟩ := Nat.exists_eq_add_of_le h₁
      have he : a^(3+k')*x^l = (a^k'*x^l)*a^3 := by rw [pow_add]; ring
      rw [he]
      apply multiple_mem V a x k' l SA ca _ ha
      intro h hh
      have h' := wa h hh
      exact ih _ (by omega) _ _ rfl
    · by_cases h₂ : 3 ≤ l
      · obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le h₂
        have he : a^k*x^(3+l') = (a^k*x^l')*x^3 := by rw [pow_add]; ring
        rw [he]
        apply multiple_mem V a x k l' SX cx _ hx
        intro h hh
        have h' := wx h hh
        exact ih _ (by omega) _ _ rfl
      · exact Submodule.subset_span ⟨k,by omega,l,by omega,rfl⟩
end

/-- Clearing a linear pivot preserves a necessary equation, including at
a common zero of its numerator and denominator. -/
theorem cleared_term {R : Type*} [CommRing R] (a d n : R)
    (h : d*a=n) (i m : ℕ) (hi : i ≤ m) :
    n^i*d^(m-i)=a^i*d^m := by
  rw [← h,mul_pow]
  calc
    (d^i*a^i)*d^(m-i) = a^i*(d^i*d^(m-i)) := by ring
    _ = a^i*d^m := by rw [← pow_add, Nat.add_sub_of_le hi]

/-- Evaluating an integral tail after the first surviving coefficient gives
a nonzero value on a nonzero element of the residue kernel. -/
theorem initial_unit_obstruction {R k : Type*} [CommRing R] [IsDomain R]
    [Field k] (red : R →+* k) {q unit rest : R} (m : ℕ)
    (hq : q ≠ 0) (hq₀ : red q = 0) (hu : red unit ≠ 0) :
    q^m * (unit + q*rest) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero m hq)
  intro h
  apply hu
  simpa [hq₀] using congrArg red h

#print axioms initial_unit_obstruction
#print axioms nine_monomials
#print axioms cleared_term
end MF25.BalancedSigmaFinite
