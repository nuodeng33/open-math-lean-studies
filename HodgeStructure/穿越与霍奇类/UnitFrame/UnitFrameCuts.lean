import UnitFramePower
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnitChart
open Finset
noncomputable section

variable {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (a : ι → ℝ) (b : κ → ℝ)

theorem flux (i : ι) (j : κ) (p : 0 < u i) (q' : 0 < v j)
    (ha : 0 < a i) (hb : b j < 0) (s : 0 < ∑ t ∈ S, u t * a t) :
    0 < (u i * a i) * (v j * -b j) / (∑ t ∈ S, u t * a t) :=
  div_pos (mul_pos (mul_pos p ha) (mul_pos q' (neg_pos.mpr hb))) s

theorem outgoing (i : ι) (s : 0 < ∑ t ∈ S, u t*a t)
    (bal : ∑ t ∈ T, v t * -b t = ∑ t ∈ S, u t*a t) :
    (∑ j ∈ T, (u i * a i) * (v j * -b j) / (∑ t ∈ S, u t*a t)) = u i * a i := by
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,← mul_sum,bal,mul_div_cancel_right₀ _ s.ne']

theorem incoming (j : κ) (s : 0 < ∑ t ∈ S, u t*a t) :
    (∑ i ∈ S, (u i * a i) * (v j * -b j) / (∑ t ∈ S, u t*a t)) = -(v j * b j) := by
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,← sum_mul,mul_div_cancel_left₀ _ s.ne',mul_neg]

theorem staysFree {e m : ℝ} (he : 0 < e) (hm : m ≤ 1)
    (balance : e*m + ∑ i ∈ S, u i*a i = 3*e) :
    2*e ≤ ∑ i ∈ S, u i*a i := by
  nlinarith

theorem freeSupply {e m : ℝ} (he : 0 < e) (hm : m ≤ 1)
    (balance : e*m + ∑ i ∈ S, u i*a i = 3*e)
    (W : κ → ℝ) (s : 0 ≤ ∑ t ∈ T, v t*W t) :
    (2*e)*(∑ t ∈ T, v t*W t) ≤ ∑ t ∈ T, ∑ i ∈ S, u i*a i*(v t*W t) := by
  have h := mul_le_mul_of_nonneg_right (staysFree S u a he hm balance) s
  simp_rw [← sum_mul]
  rw [← mul_sum]
  exact h

theorem deletionBound {x : ℝ} {e : ℕ} (hx : 0 ≤ x) (xsmall : x ≤ 1)
    (e0 : 2 ≤ (e:ℕ)) : x^(e:ℕ) ≤ x^2 := by
  exact pow_le_pow_of_le_one hx xsmall e0

theorem wrongSign {n : ℕ} {c b e d G : ℝ}
    (hn : 2 ≤ n) (hb : 0 ≤ b) (he : 0 < e) (h1 : e ≤ 1)
    (small : b*e < c) (paid : d ≤ b*e^n) (base : c*e ≤ G) :
    0 < G-d := by
  have h := mul_le_mul_of_nonneg_left (deletionBound he.le h1 hn) hb
  have u := mul_lt_mul_of_pos_right small he
  nlinarith

end
end UnitChart
