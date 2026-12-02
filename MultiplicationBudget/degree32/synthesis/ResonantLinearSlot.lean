import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

namespace MF25.ResonantLinearSlot
variable {K : Type*} [Field K] [CharZero K]

theorem next_slots (d : K) (s9 : 6144*d^2+8608*d+755=0)
    (s5 : -3072*d^2-5120*d-525=0) : False := by
  have hd : d= -295/1632 := by
    linear_combination (-1/1632:K)*s9-(2/1632:K)*s5
  rw [hd] at s9
  norm_num at s9

theorem critical_sqrt (u : K) (h : 12*u^2+36*u-13=0) :
    (3*u+9/2)^2=30 := by linear_combination (3/4:K)*h

theorem nonsquare_30 (x : ℚ) : x^2 ≠ 30 := by
  intro hx
  have h : IsSquare ((30:ℕ) : ℚ) := ⟨x, by simpa [pow_two] using hx.symm⟩
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp h
  by_cases h5 : n ≤ 5
  · nlinarith [Nat.mul_self_le_mul_self h5]
  · have h6 : 6 ≤ n := by omega
    nlinarith [Nat.mul_self_le_mul_self h6]

#print axioms next_slots
#print axioms critical_sqrt
#print axioms nonsquare_30
end MF25.ResonantLinearSlot
