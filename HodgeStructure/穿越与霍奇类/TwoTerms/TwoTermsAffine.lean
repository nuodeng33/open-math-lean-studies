import TwoTermsShift

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem affine {d : ℕ} {f : ℚ → A} (h : Bound d f) (a b : A) :
    Bound (d+1) (fun t => (a - t • b)*f t) := by
  simp only [sub_mul,smul_mul_assoc]
  exact minus (increase (push_left h a) (by omega)) (shift (push_left h b))

end TwoTerms
