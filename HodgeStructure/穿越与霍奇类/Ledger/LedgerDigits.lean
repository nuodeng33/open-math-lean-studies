import LedgerDifference

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
variable (H : ℤ) (p : I → ℕ) (v : I → ℤ)

def tailAt (n : ℕ) : ℤ := ∑ i, if n ≤ p i then H^(p i-n) * v i else 0

def coefficient (p : I → ℕ) (v : I → ℤ) (n : ℕ) : ℤ :=
  ∑ i, if p i = n then v i else 0

theorem lowerDigit (n : ℕ) :
    tailAt H p v n = coefficient p v n + H * tailAt H p v (n+1) := by
  unfold tailAt coefficient
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (p i) n with h|h|h
  · simp [h.ne,not_le.mpr h,show ¬n+1 ≤ p i by omega]
  · simp [h]
  · simp only [ite_eq_left h.le, ite_eq_right h.ne', ite_eq_left (show n+1 ≤ p i from h), zero_add]
    rw [show p i-n=p i-(n+1)+1 by omega,pow_succ',mul_assoc]

theorem limitDigit (n : ℕ) : |coefficient p v n| ≤ ∑ i, |v i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases h : p i = n
  · simp [h]
  · simp [h]

theorem readAll (hh : ∑ i, |v i| < H) (hz : ∑ i, H^(p i) * v i = 0) :
    ∀ n, coefficient p v n = 0 := by
  have step (n : ℕ) (h : tailAt H p v n = 0) :
      coefficient p v n = 0 ∧ tailAt H p v (n+1) = 0 := by
    rw [lowerDigit] at h
    exact boundedPart ((limitDigit p v n).trans_lt hh) h
  have all (n : ℕ) : tailAt H p v n = 0 := by
    induction n with
    | zero => simpa [tailAt] using hz
    | succ n ih => exact (step n ih).2
  exact fun n => (step n (all n)).1

end
end ParallelTrace
