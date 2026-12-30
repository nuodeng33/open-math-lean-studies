import KSFinalMtBasic

namespace KSFinal
namespace MomentTrace



variable {ι K E S : Type*} [Fintype ι] [Field K] [CharZero K]
variable [Ring E] [CommRing S] {n : ι → ℕ} {m : ι → ℤ}

omit [CharZero K] in
theorem commute_of_pairing (π : E →+* Blocks K n) (hπ : Function.Surjective π)
    (q : E →+* S) (ℓ : S → K)
    (h : ∀ e : E, signedTrace m (π e) = ℓ (q e)) :
    ∀ a b c : Blocks K n, signedTrace m (a * (b * c - c * b)) = 0 := by
  intro a b c
  obtain ⟨u, rfl⟩ := hπ a
  obtain ⟨v, rfl⟩ := hπ b
  obtain ⟨w, rfl⟩ := hπ c
  have hz : ℓ 0 = 0 := by
    simpa [signedTrace] using (h 0).symm
  rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, h]
  simp [mul_comm (q w) (q v), hz]

/-- A signed trace which factors through a commutative evaluation uses only
one-dimensional simple blocks. The split quotient is input data. -/
theorem scalar_formula (π : E →+* Blocks K n) (hπ : Function.Surjective π)
    (q : E →+* S) (ℓ : S → K)
    (h : ∀ e : E, signedTrace m (π e) = ℓ (q e))
    (hn : ∀ i, 0 < n i) (e : E) :
    ℓ (q e) = ∑ i, if n i = 1 then
        (m i : K) * π e i ⟨0, hn i⟩ ⟨0, hn i⟩ else 0 := by
  rw [← h]
  exact signed_on_lines (commute_of_pairing π hπ q ℓ h) hn _

theorem positive_cost_le (p q : ι → ℕ) :
    (∑ i, if n i = 1 then p i - q i else 0) ≤ ∑ i, p i * n i := by
  refine Finset.sum_le_sum ?_
  intro i _
  split
  next he => rw [he, mul_one]; exact Nat.sub_le _ _
  next => exact Nat.zero_le _

end MomentTrace
end KSFinal
