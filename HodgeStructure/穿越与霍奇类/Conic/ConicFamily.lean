import ConicDouble
import Mathlib.Data.Nat.GCD.BigOperators

namespace Conic
open MvPolynomial Finset
noncomputable section

variable {I J : Type*} [Fintype I]

def active (D : Finset J) (n : J → ℕ) (p : ℕ) := D.filter (fun j => p ∣ n j)

theorem power_survives (D : Finset J) (n : J → ℕ) (p k : ℕ) (hp : p.Prime)
    (h : p^k ∣ ∏ i ∈ D, n i) : p^k ∣ ∏ i ∈ active D n p, n i := by
  have a : Nat.Coprime p (∏ i ∈ D.filter (fun i => ¬p ∣ n i), n i) :=
    Nat.coprime_prod_right_iff.mpr (fun _ hi => hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2)
  apply (a.pow_left k).dvd_of_dvd_mul_right
  unfold active
  rwa [prod_filter_mul_prod_filter_not]

def inputs (D : Finset J) (n : J → ℕ) (r : ℕ) (Q : MvPolynomial I ℤ)
    (L : J → Linear I ℤ) :=
  ∀ U ⊆ D, ∃ F G : MvPolynomial (More I) ℤ,
    (((∏ i ∈ U, n i) : ℕ) : MvPolynomial (More I) ℤ)*F =
      r*(∏ i ∈ U, linear (L i)) + plane Q*G

def full_period (D : Finset J) (n : J → ℕ) (L : J → Linear I ℤ) :=
  ∀ i ∈ D, ∀ (p : ℕ) [Fact p.Prime], p ∣ n i → seen (residue p (L i))

theorem period_lower {D : Finset J} {n : J → ℕ} {r : ℕ} {Q : MvPolynomial I ℤ}
    {L : J → Linear I ℤ}
    (input : inputs D n r Q L) (orders : full_period D n L)
    (active_test : ∀ (p : ℕ) [Fact p.Prime], bent (reduce p Q)) :
    (∏ i ∈ D, n i) ∣ r := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,G,h⟩ := input (active D n p) (filter_subset _ _)
  apply chart_order (active D n p) L F G Q h (active_test p) _ k
    (power_survives D n p k hp hk)
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact orders j a p b

end
end Conic
