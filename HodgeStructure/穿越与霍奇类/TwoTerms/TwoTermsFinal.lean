import TwoTermsEnd

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem two_terms (a b : A) {m : ℕ} (s : Finset ℚ) (hs : m < s.card)
    (hz : ∀ t ∈ s, (a+b-t • (a*b))^m = 0) : a^(2*m) = 0 := by
  cases m with
  | zero =>
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hs
    simpa using hz t ht
  | succ n =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact terminate (inverse_bound a b n) (right_inverse a b s hs hz)

end TwoTerms
