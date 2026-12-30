import ConicFamily
import Mathlib.Data.Fintype.Option

namespace Conic
open MvPolynomial Finset
noncomputable section

variable {I J : Type*}

theorem both_planes (P : MvPolynomial I ℤ) (h : constantCoeff P = 0)
    (p : ℕ) [Fact p.Prime] : bent (reduce p (plane P)) := by
  rw [reduce_plane]
  apply bent_plane
  simp [reduce,constantCoeff_map,h]

def primitive (n : ℕ) (l : Linear I ℤ) :=
  ∀ p : ℕ, p.Prime → p ∣ n →
    ¬ ((p:ℤ) ∣ l.a ∧ (p:ℤ) ∣ l.b ∧ ∀ i, (p:ℤ) ∣ l.c i)

theorem detects {D : Finset J} {n : J → ℕ} {L : J → Linear I ℤ}
    (h : ∀ i ∈ D, primitive (n i) (L i)) : full_period D n L := by
  intro i hi p hp hd
  have t := h i hi p hp.out hd
  by_contra hh
  apply t
  have ht : ¬ seen (residue p (L i)) := hh
  simp only [seen, residue, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd,
    not_or, not_not, not_exists] at ht
  exact ht

theorem index_exact [Fintype I] {D : Finset J} {n : J → ℕ} {r : ℕ} {P : MvPolynomial I ℤ}
    {L : J → Linear (More I) ℤ}
    (h : constantCoeff P = 0)
    (tested : inputs D n r (plane P) L)
    (orders : ∀ i ∈ D, primitive (n i) (L i))
    (witness : r ∣ ∏ i ∈ D, n i) : r = ∏ i ∈ D, n i := by
  exact Nat.dvd_antisymm witness (period_lower tested (detects orders) (both_planes P h))

end
end Conic
