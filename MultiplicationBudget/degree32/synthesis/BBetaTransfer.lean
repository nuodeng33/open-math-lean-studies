import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Ring.Parity

namespace MF25.BBetaTransfer

/-- Each summand is f times (2*j + w). Only the distinguished index
contributes odd parity, even when the signed orders are negative. -/
theorem odd_transfer {ι : Type*} [Fintype ι] (e f : ι → ℕ) (j w : ι → ℤ)
    (he : ∀ i, (e i : ℤ) - 1 = j i + w i)
    (i₀ : ι) (hf : f i₀ = 1) (hw : w i₀ = 1)
    (hrest : ∀ i, i ≠ i₀ → Even (f i) ∨ Even (w i)) :
    Odd (∑ i, (f i : ℤ) * (j i + (e i : ℤ) - 1)) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  apply Odd.add_even
  · rw [hf, Nat.cast_one, one_mul]
    have h := he i₀
    exact ⟨j i₀, by omega⟩
  · apply Finset.even_sum
    intro i hi
    rcases hrest i (Finset.mem_erase.mp hi).1 with h | h
    · obtain ⟨k, hk⟩ := h
      have hf' : Even (f i : ℤ) := ⟨(k : ℤ), by omega⟩
      exact hf'.mul_right _
    · obtain ⟨k, hk⟩ := h
      have he' := he i
      have hj : Even (j i + (e i : ℤ) - 1) := ⟨j i + k, by omega⟩
      exact hj.mul_left _

/-- A parity obstruction to equal positive and negative real counts,
with nonreal points counted in conjugate pairs. -/
theorem real_count {m b r s : ℕ} (ht : 2*m = r+s+2*b) (ho : Odd (m+s+b)) :
    r ≠ s ∧ r+s ≥ 2 := by
  obtain ⟨k, hk⟩ := ho
  omega

#print axioms odd_transfer
#print axioms real_count

end MF25.BBetaTransfer
