import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

namespace KSFinal
namespace MomentTrace

variable {ι K : Type*} [Fintype ι] [Field K] [CharZero K]

/-- Matrix blocks in an explicitly split semisimple quotient. -/
abbrev Blocks (K : Type*) (n : ι → ℕ) :=
  ∀ i, Matrix (Fin (n i)) (Fin (n i)) K

/-- Signed trace on a product of blocks. Multiplicities are actual integers. -/
noncomputable def signedTrace {n : ι → ℕ} (m : ι → ℤ) (a : Blocks K n) : K :=
  ∑ i, (m i : K) * (a i).trace

variable {n : ι → ℕ} {m : ι → ℤ}

theorem trace_test (i : ι) (x y : Fin (n i)) (hxy : x ≠ y) :
    ∃ a b c : Blocks K n, signedTrace m (a * (b * c - c * b)) = (m i : K) := by
  classical
  let a : Blocks K n := Pi.single i (Matrix.single x x (1 : K))
  let b : Blocks K n := Pi.single i (Matrix.single x y (1 : K))
  let c : Blocks K n := Pi.single i (Matrix.single y x (1 : K))
  refine ⟨a, b, c, ?_⟩
  unfold signedTrace
  rw [Finset.sum_eq_single i]
  · simp [a, b, c, mul_sub, hxy]
  · intro j _ hj
    simp [a, hj]
  · simp

theorem signed_vanish (h : ∀ a b c : Blocks K n,
    signedTrace m (a * (b * c - c * b)) = 0) (i : ι) (hi : 1 < n i) :
    m i = 0 := by
  obtain ⟨a, b, c, ht⟩ := trace_test (K := K) (m := m) i
    ⟨0, Nat.zero_lt_of_lt hi⟩ ⟨1, hi⟩ (by simp)
  rw [h] at ht
  exact_mod_cast ht.symm

theorem signed_on_lines (h : ∀ a b c : Blocks K n,
    signedTrace m (a * (b * c - c * b)) = 0)
    (hn : ∀ i, 0 < n i) (a : Blocks K n) :
    signedTrace m a = ∑ i, if n i = 1 then
        (m i : K) * a i ⟨0, hn i⟩ ⟨0, hn i⟩ else 0 := by
  unfold signedTrace
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : n i = 1
  · rw [ite_eq_left hi]
    congr 1
    unfold Matrix.trace
    rw [Finset.sum_eq_single (⟨0, hn i⟩ : Fin (n i))]
    · rfl
    · intro j _ hj
      exact (hj (by apply Fin.ext; simp; omega)).elim
    · simp
  · have hn' := hn i
    rw [ite_eq_right hi, signed_vanish h i (by omega)]
    simp

end MomentTrace
end KSFinal
