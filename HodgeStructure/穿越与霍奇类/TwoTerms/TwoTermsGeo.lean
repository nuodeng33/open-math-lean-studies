import TwoTermsIdConst

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

def part (c : A) : ℕ → A
  | 0 => 0
  | k+1 => 1+c*part c k

omit [Algebra ℚ A] in
theorem part_identity (c : A) (m : ℕ) :
    (1-c)*part c m = 1-c^m := by
  induction m with
  | zero => simp [part]
  | succ m ih =>
    rw [part,pow_succ']
    have h := congrArg (fun a : A => c*a) ih
    change c*((1-c)*part c m) = c*(1-c^m) at h
    rw [show (1-c)*(1+c*part c m)=1-c+c*((1-c)*part c m) by noncomm_ring,h]
    noncomm_ring

end TwoTerms
