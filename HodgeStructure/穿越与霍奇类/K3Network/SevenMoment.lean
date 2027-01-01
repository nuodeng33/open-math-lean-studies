import SevenPowers
import Mathlib.Tactic.IntervalCases

namespace KSSeven

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem moment0 : (D*T^0).trace = 0 := by
  rw [pow_zero,mul_one]
  decide +kernel

theorem moment1 : (D*T^1).trace = -1 := by
  rw [pow_one]
  decide +kernel

theorem moment2 : (D*T^2).trace = 0 := by
  rw [power2]
  decide +kernel

theorem moment3 : (D*T^3).trace = 0 := by
  rw [power3]
  decide +kernel

theorem moment4 : (D*T^4).trace = 0 := by
  rw [power4]
  decide +kernel

theorem moment5 : (D*T^5).trace = 0 := by
  rw [power5]
  decide +kernel

theorem moment6 : (D*T^6).trace = 0 := by
  rw [power6]
  decide +kernel

theorem moment (i : ℕ) :
    (D*T^i).trace = if i = 1 then -1 else 0 := by
  by_cases hi : i < 7
  · interval_cases i
    · exact moment0
    · exact moment1
    · exact moment2
    · exact moment3
    · exact moment4
    · exact moment5
    · exact moment6
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ i by omega)
    rw [pow_add,power7,zero_mul,mul_zero, Matrix.trace_zero,
      ite_eq_right (show 7+k ≠ 1 by omega)]

theorem selected {E : Type} [AddCommGroup E] (f : ℕ → E) :
    ∑ i ∈ Finset.range 7, (D*T^i).trace • f i = -f 1 := by
  simp only [moment, ite_smul, neg_one_smul, zero_smul]
  simp

end KSSeven