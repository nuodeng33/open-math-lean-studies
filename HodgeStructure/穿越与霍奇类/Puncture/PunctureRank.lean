import PuncturePair
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Puncture

open Module LinearMap

variable {K A D C J : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
  [AddCommGroup C] [Module K C] [AddCommGroup J] [Module K J]

variable {ν : A →ₗ[K] J} {j : D →ₗ[K] C} {δ : LinearMap.ker j →ₗ[K] J}

/-- All primitive targets use one fixed finite boundary. The target group
J is allowed to have infinite dimension, even over the field of coefficients. -/
def Covers (ν : A →ₗ[K] J) (j : D →ₗ[K] C) (δ : LinearMap.ker j →ₗ[K] J) : Prop :=
  ∀ a, ∃ z, δ z = ν a

theorem ranges : Covers ν j δ ↔ LinearMap.range ν ≤ LinearMap.range δ := by
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact h a
  · exact fun h a => h ⟨a,rfl⟩

variable [Module.Finite K D]

theorem positive_use (hj : j ≠ 0) : 0 < finrank K (LinearMap.range j) := by
  have hn : LinearMap.range j ≠ ⊥ := fun h => hj (LinearMap.range_eq_bot.mp h)
  exact Nat.pos_of_ne_zero (fun h => hn (Submodule.finrank_eq_zero.mp h))

theorem rank_bound (hi : Function.Injective ν) (h : Covers ν j δ) :
    finrank K A ≤ finrank K (LinearMap.range δ) := by
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono (ranges.mp h)

theorem sum_bound (hi : Function.Injective ν) (h : Covers ν j δ) :
    finrank K A + finrank K (LinearMap.range j) ≤ finrank K D := by
  have u := (rank_bound hi h).trans δ.finrank_range_le
  rw [← j.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add_left u _

theorem sharp_lower (hj : j ≠ 0) (hi : Function.Injective ν) (h : Covers ν j δ) :
    finrank K A + 1 ≤ finrank K D := by
  have hk := positive_use hj
  exact (Nat.add_le_add_left hk _).trans (sum_bound hi h)

theorem component_lower {ι : Type*} [Fintype ι] {i : (ι → K) →ₗ[K] C}
    {d : LinearMap.ker i →ₗ[K] J} (hj : i ≠ 0)
    (hi : Function.Injective ν) (h : Covers ν i d) :
    finrank K A + 1 ≤ Fintype.card ι := by
  simpa only [Module.finrank_pi] using sharp_lower hj hi h

end Puncture
