import TwoTermsGeo

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem part_bound (h k : A) (n : ℕ) :
    Bound (2*n) (fun t : ℚ => part (t • (h-t • k)) (n+1)) := by
  induction n with
  | zero => simpa [part] using (fixed (1 : A) 0)
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    change Bound _ (fun t : ℚ => 1 + (t • (h-t • k))*part (t • (h-t • k)) (n+1))
    simp only [smul_mul_assoc]
    exact plus (fixed 1 _) (shift (affine ih h k))

def candidate (a b : A) (m : ℕ) (t : ℚ) : A :=
  (1 - t • b) * part (t • (a+b-t • (a*b))) m

theorem inverse_bound (a b : A) (n : ℕ) :
    Bound (2*n+1) (candidate a b (n+1)) :=
  affine (part_bound (a+b) (a*b) n) 1 b

end TwoTerms
