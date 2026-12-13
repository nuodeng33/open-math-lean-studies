import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MF25.AGBoundary

theorem product_identity (c d e g h x y : ℝ) (hd : d = -c*(x+y)) (he : e = c*x*y) :
    c*(c*h^2 - d*g*h + e*g^2) = c^2*(g*x+h)*(g*y+h) := by
  rw [hd, he]
  ring

theorem endpoint_signs (c d e g h x y : ℝ) (hxy : x < y)
    (hd : d = -c*(x+y)) (he : e = c*x*y) :
    (0 < (2*c*x+d)*(g*x+h) ∧ 0 < (2*c*y+d)*(g*y+h)) ↔
    (0 < c*g ∧ c*(c*h^2 - d*g*h + e*g^2) < 0) := by
  let u := c*(g*x+h)
  let v := c*(g*y+h)
  have hp : 0 < y-x := sub_pos.mpr hxy
  have hx : (2*c*x+d)*(g*x+h) = (y-x)*(-u) := by unfold u; rw [hd]; ring
  have hy : (2*c*y+d)*(g*y+h) = (y-x)*v := by unfold v; rw [hd]; ring
  have hprod : c*(c*h^2 - d*g*h + e*g^2) = u*v := by
    rw [product_identity c d e g h x y hd he]
    unfold u v
    ring
  have hdiff : v-u = (y-x)*(c*g) := by unfold u v; ring
  rw [hx, hy, hprod, mul_pos_iff_of_pos_left hp, mul_pos_iff_of_pos_left hp, neg_pos]
  constructor
  · rintro ⟨hu, hv⟩
    have hlt : 0 < v-u := sub_pos.mpr (hu.trans hv)
    rw [hdiff, mul_pos_iff_of_pos_left hp] at hlt
    exact ⟨hlt, mul_neg_of_neg_of_pos hu hv⟩
  · rintro ⟨hg, huv⟩
    have hlt : 0 < v-u := hdiff.symm ▸ mul_pos hp hg
    rcases mul_neg_iff.mp huv with hbad | hgood
    · linarith
    · exact hgood

theorem count : (6*3 + 6*5 + 6*5 + 3*25 + 4*8 + 3*11 + 4*4 + 10 : ℕ) = 244 := by
  decide

#print axioms product_identity
#print axioms endpoint_signs
#print axioms count

end MF25.AGBoundary
