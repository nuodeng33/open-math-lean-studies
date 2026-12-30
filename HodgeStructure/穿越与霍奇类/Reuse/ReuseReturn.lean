import ReuseTrace

open Module
noncomputable section
namespace Reuse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]


variable [IsAlgClosed K] [CharZero K]
variable {E : Type*} [AddCommGroup E] [Module K E]

/-- A tested output with value one makes the returned input a fixed vector.
The trace tests land in the supplied subspace when evaluated on that test. -/
theorem expose (A : Submodule K E) (ℓ : E →ₗ[K] K)
    {v : V} (hv : v ≠ 0) (u : End K V) (fixed : u v = v)
    (read : ∀ n : ℕ, 0 < n → n ≤ finrank K V →
      ∃ a ∈ A, ℓ a = LinearMap.trace K V (u^n)) :
    ∃ a ∈ A, ℓ a ≠ 0 := by
  obtain ⟨n,hn,hd,hz⟩ := detected fixed hv
  obtain ⟨a,ha,he⟩ := read n hn hd
  exact ⟨a,ha,he ▸ hz⟩

end Reuse
end
