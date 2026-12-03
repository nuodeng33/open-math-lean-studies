import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace MF25.TropicalCarriers

/-- At a strictly positive barycentre the cost gap vanishes exactly for
monomials attaining the common minimum at every generating position. -/
theorem common_min {ι : Type*} (I : Finset ι) (weight gap : ι → ℚ)
    (hw : ∀ i ∈ I, 0 < weight i) (hg : ∀ i ∈ I, 0 ≤ gap i) :
    (∑ i ∈ I, weight i * gap i) = 0 ↔ ∀ i ∈ I, gap i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw i hi).le (hg i hi))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i hi)).resolve_left (hw i hi).ne'
  · intro h i hi
    simp [h i hi]

/-- Each cleared guard has the same vanishing locus in the torus after
a unit pivot. The section x=q/p is recorded by p*x=q. -/
theorem clear_guard {K : Type*} [Field K] (p q x : K) (h : p*x=q)
    (N : ℕ) (coeff : ℕ → K) :
    ∑ i ∈ Finset.range (N+1), coeff i * q^i * p^(N-i) =
    (∑ i ∈ Finset.range (N+1), coeff i * x^i) * p^N := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : p^i * p^(N-i) = p^N := by rw [← pow_add, Nat.add_sub_of_le hi']
  rw [← h, mul_pow]
  calc
    _ = (coeff i * x^i) * (p^i * p^(N-i)) := by ring
    _ = _ := by rw [he]

theorem unit_factor {K : Type*} [Field K] {d g f h u : K}
    (hd : g=d*u) (hg : g ≠ 0) (hf : f=d*h) : f=0 ↔ h=0 := by
  have dn : d ≠ 0 := fun z => hg (by simp [hd,z])
  simp [hf,dn]

#print axioms common_min
#print axioms clear_guard
#print axioms unit_factor

end MF25.TropicalCarriers
