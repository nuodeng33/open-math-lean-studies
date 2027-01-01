import TwoTermsInterpolate

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem short_word (a b : A) (t : ℚ) :
    (1 - t • a)*(1 - t • b) = 1 - t • (a+b-t • (a*b)) := by
  simp only [sub_mul,mul_sub,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub]
  noncomm_ring

theorem across (a b : A) {m : ℕ} (s : Finset ℚ) (hs : m < s.card)
    (hz : ∀ t ∈ s, (a+b-t • (a*b))^m = 0) (t : ℚ) :
    (t • (a+b-t • (a*b)))^m = 0 := by
  rw [smul_pow,interpolate (affine_power (a+b) (a*b) m) s hs hz t,smul_zero]

end TwoTerms
