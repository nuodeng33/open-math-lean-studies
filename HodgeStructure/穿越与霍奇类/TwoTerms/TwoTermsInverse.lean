import TwoTermsDegree

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem right_inverse (a b : A) {m : ℕ} (s : Finset ℚ) (hs : m < s.card)
    (hz : ∀ t ∈ s, (a+b-t • (a*b))^m = 0) (t : ℚ) :
    (1-t • a)*candidate a b m t = 1 := by
  rw [candidate,← mul_assoc,short_word,part_identity,across a b s hs hz,sub_zero]

theorem inverse_step {a : A} {r : ℚ → A} (h : ∀ t : ℚ, (1-t • a)*r t = 1)
    (t : ℚ) : r t = 1+t • (a*r t) := by
  have hh := h t
  rw [sub_mul,one_mul,smul_mul_assoc] at hh
  exact sub_eq_iff_eq_add.mp hh

end TwoTerms
