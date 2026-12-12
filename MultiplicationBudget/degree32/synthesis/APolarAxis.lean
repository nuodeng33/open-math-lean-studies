import Mathlib.Tactic

namespace MF25.APolarAxis

theorem positive_product (d L : ℝ) (hd : 0 ≤ d) (hl : L ≠ 0) :
    0 < (3*d + 8*L^2)*(d^2 + 30*d*L^2 + 32*L^4) := by
  positivity

theorem opposite_values (r S Yp Yn : ℝ) (hr : 0 < r) (hs : S ≠ 0)
    (he : Yp - Yn = 2*(19/24)*S*r^3) (hy : Yp*Yn < 0) :
    0 < S*r*Yp ∧ 0 < S*(-r)*Yn := by
  rcases lt_or_gt_of_ne hs with hn | hp
  · have hlt : Yp < Yn := by
      apply sub_neg.mp
      rw [he]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn) (by positivity)
    rcases mul_neg_iff.mp hy with h | h
    · linarith
    · exact ⟨mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hn hr) h.1,
        mul_pos (mul_pos_of_neg_of_neg hn (neg_neg_of_pos hr)) h.2⟩
  · have hlt : Yn < Yp := by
      apply sub_pos.mp
      rw [he]
      positivity
    rcases mul_neg_iff.mp hy with h | h
    · exact ⟨mul_pos (mul_pos hp hr) h.1,
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp (neg_neg_of_pos hr)) h.2⟩
    · linarith

theorem same_sign_values (r S Yp Yn : ℝ) (hr : 0 < r) (hs : S ≠ 0)
    (hy : 0 < Yp*Yn) : (S*r*Yp)*(S*(-r)*Yn) < 0 := by
  rw [show (S*r*Yp)*(S*(-r)*Yn) = -((S*r)^2*(Yp*Yn)) by ring]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hs hr.ne')) hy)

theorem scalar_identity (u v A : ℝ) (ha : A ≠ 0) :
    (7/3)*u^2*v + (-11*u*v/(3*A))*(-2*u*A) = (29/3)*u^2*v := by
  field_simp
  ring

#print axioms positive_product
#print axioms opposite_values
#print axioms same_sign_values
#print axioms scalar_identity

end MF25.APolarAxis
