import TwoTermsAffine

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem affine_power (a b : A) (m : ℕ) :
    Bound m (fun t : ℚ => (a - t • b)^m) := by
  induction m with
  | zero => simpa using (fixed (1 : A) 0)
  | succ m ih =>
    simp only [pow_succ']
    exact affine ih a b

end TwoTerms
