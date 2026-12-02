import Mathlib.Tactic

namespace MF25.SexticResonance
variable {K : Type*} [Field K] [CharZero K]

/-- The seventh and sixth leading slots and the next ninth slot already
exclude every residue field of characteristic zero. -/
theorem incompatible (u v : K)
    (s7 : 10*u+4*v-1=0) (s6 : 4*u^3-7*u-4*v+1=0)
    (s9 : 120*u^2-150*u+151=0) : False := by
  have h : u*(4*u^2+3)=0 := by linear_combination s7+s6
  rcases mul_eq_zero.mp h with h | h
  · rw [h] at s9
    norm_num at s9
  · have hu : u=61/150 := by
      linear_combination (1/5:K)*h-(1/150:K)*s9
    rw [hu] at h
    norm_num at h

#print axioms incompatible
end MF25.SexticResonance
