import TwoTermsCoeff

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem terminate {a : A} {r : ℚ → A} {d : ℕ} (hr : Bound d r)
    (h : ∀ t : ℚ, (1-t • a)*r t = 1) : a^(d+1) = 0 := by
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  obtain ⟨p,hp,ep⟩ := hr l
  have he := values hr h l ep (d+1)
  rw [hl,coeff_eq_zero_of_natDegree_lt (by omega)] at he
  exact zero_ne_one he

end TwoTerms
