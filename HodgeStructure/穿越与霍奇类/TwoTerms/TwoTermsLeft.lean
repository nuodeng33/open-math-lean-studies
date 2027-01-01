import TwoTermsSum

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

def pre (a : A) (l : A →ₗ[ℚ] ℚ) : A →ₗ[ℚ] ℚ where
  toFun x := l (a*x)
  map_add' x y := by rw [mul_add,map_add]
  map_smul' t x := by simp

theorem push_left {d : ℕ} {f : ℚ → A} (h : Bound d f) (a : A) :
    Bound d (fun t => a*f t) :=
  fun l => h (pre a l)

end TwoTerms
