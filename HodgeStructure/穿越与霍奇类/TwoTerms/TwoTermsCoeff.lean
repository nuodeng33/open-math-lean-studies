import TwoTermsEquation

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem values {a : A} {r : ℚ → A} {d : ℕ} (hr : Bound d r)
    (h : ∀ t : ℚ, (1-t • a)*r t = 1) (l : A →ₗ[ℚ] ℚ) {p : ℚ[X]}
    (hp : ∀ t, p.eval t = l (r t)) (j : ℕ) :
    p.coeff j = l (a^j) := by
  induction j generalizing l p with
  | zero =>
    have h0 := h 0
    simp at h0
    rw [coeff_zero_eq_eval_zero, hp,h0,pow_zero]
  | succ j ih =>
    obtain ⟨q,_,hq⟩ := hr (pre a l)
    rw [dual_rule h l hp hq,coeff_add,coeff_C,coeff_mul_X,ih _ hq]
    simp [pre,pow_succ']

end TwoTerms
