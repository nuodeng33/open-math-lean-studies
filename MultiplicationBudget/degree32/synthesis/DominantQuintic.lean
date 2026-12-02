import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

namespace MF25.DominantQuintic
variable {K : Type*} [Field K] [CharZero K]

theorem quadratic_root (g : K) (h : 240*g^2-280*g+63=0) :
    (30*g-35/2)^2=70 := by
  linear_combination (15/4:K)*h

theorem nonsquare_70 (b : ℚ) : b^2 ≠ 70 := by
  intro h
  have hs : IsSquare ((70:ℕ) : ℚ) := ⟨b, by simpa [pow_two] using h.symm⟩
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hs
  by_cases h8 : n ≤ 8
  · nlinarith [Nat.mul_self_le_mul_self h8]
  · have h9 : 9 ≤ n := by omega
    nlinarith [Nat.mul_self_le_mul_self h9]

theorem last_direction (v g : K)
    (h5 : v^2*(4*v-3)=0)
    (h7 : 1-2*v*(15/8-3*g/2)-v^2*(-25/8+9*g/2)=0) :
    v=3/4 ∧ g= -7/36 ∧ 1-v^2*(15/8-3*g/2)= -7/32 := by
  rcases mul_eq_zero.mp h5 with h | h
  · rw [pow_eq_zero h] at h7
    norm_num at h7
  · have hv : v=3/4 := by linear_combination (1/4:K)*h
    rw [hv] at h7 ⊢
    have hg : g= -7/36 := by linear_combination (-32/9:K)*h7
    rw [hg]
    norm_num

#print axioms quadratic_root
#print axioms nonsquare_70
#print axioms last_direction
end MF25.DominantQuintic
