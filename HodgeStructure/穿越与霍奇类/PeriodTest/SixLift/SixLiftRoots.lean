import SixLiftCenter
import Mathlib.Tactic.NormNum

namespace SixLift
variable {K : Type*} [Field K] [CharZero K]

theorem roots_distinct {p r d A B : K} (hd : d ≠ 0)
    (ha : 4*r*A = p+d) (hb : 4*r*B = p-d) : A ≠ B := by
  intro h
  subst B
  apply hd
  have ht : (2:K)*d = 0 := by linear_combination hb-ha
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

theorem plus_iff {p r d A B : K} (hr : r ≠ 0)
    (h : d^2 = p^2-8*p*r^2) (ha : 4*r*A = p+d) (hb : 4*r*B = p-d) (t : K) :
    plus p r t = 0 ↔ t = A ∨ t = B := by
  have hz : -(8*r) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hr)
  have hz' : 4*r ≠ 0 := mul_ne_zero (by norm_num) hr
  rw [← mul_eq_zero_iff_left hz, ← disc_identity h, mul_eq_zero, sub_eq_zero,
      sub_eq_zero, ← ha, ← hb, mul_right_inj' hz', mul_right_inj' hz']

theorem plus_avoids {p r t : K} (hp : p ≠ 0) (hr : r ≠ 0) (hs : plus p r t = 0) :
    t ≠ 0 ∧ t ≠ r := by
  constructor
  · rintro rfl
    apply mul_ne_zero hp hr
    unfold plus at hs
    linear_combination -hs
  · rintro rfl
    apply mul_ne_zero (show (2:K) ≠ 0 by norm_num) (pow_ne_zero 3 hr)
    unfold plus at hs
    linear_combination -hs

/-- At the given marked point the cubic has exactly three distinct nonzero
roots. The two roots A and B have sign + and the remaining root has sign -. -/
theorem signed_three {p r d s : K} (l k : K)
    (hp : p ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hd : d ≠ 0) (h : d^2 = p^2-8*p*r^2) :
    ∃ A B : K, A ≠ B ∧ A ≠ 0 ∧ B ≠ 0 ∧ A ≠ r ∧ B ≠ r ∧ r ≠ 0 ∧
      (∀ t : K, (pencil s p 0 l k 0 0 0 0 t).hit r = 0 ↔ t = r ∨ t = A ∨ t = B) ∧
      (pencil s p 0 l k 0 0 0 0 A).value r = s*A^3 ∧
      (pencil s p 0 l k 0 0 0 0 B).value r = s*B^3 ∧
      (pencil s p 0 l k 0 0 0 0 r).value r = -(s*r^3) := by
  let A := (p+d)/(4*r)
  let B := (p-d)/(4*r)
  have hz : 4*r ≠ 0 := mul_ne_zero (by norm_num) hr
  have ha : 4*r*A = p+d := mul_div_cancel₀ _ hz
  have hb : 4*r*B = p-d := mul_div_cancel₀ _ hz
  have hA := (plus_iff hr h ha hb A).2 (Or.inl rfl)
  have hB := (plus_iff hr h ha hb B).2 (Or.inr rfl)
  obtain ⟨hA0,hAr⟩ := plus_avoids hp hr hA
  obtain ⟨hB0,hBr⟩ := plus_avoids hp hr hB
  refine ⟨A,B,roots_distinct hd ha hb,hA0,hB0,hAr,hBr,hr,?_,
    center_plus s p l k r A hA, center_plus s p l k r B hB, center_minus s p l k r⟩
  intro t
  rw [center_hit, mul_eq_zero, mul_eq_zero_iff_left hs, sub_eq_zero,
      plus_iff hr h ha hb t]

end SixLift
