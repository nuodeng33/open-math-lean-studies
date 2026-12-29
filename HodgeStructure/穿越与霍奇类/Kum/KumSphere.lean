import KumAverage

namespace KumData.Orbit
open Finset
theorem secant (x b : ℚ) (hp : 0 ≤ b) (h : x^2 + b < 1) :
    ∃ t : ℚ, 1 < t ∧ (1+t*(x-1))^2 + t^2*b = 1 ∧
      0 < t⁻¹ ∧ 0 < 1-t⁻¹ ∧ (1-t⁻¹) + t⁻¹*(1+t*(x-1)) = x ∧ t⁻¹*t = 1 := by
  have hx : x < 1 := by nlinarith [sq_nonneg (x-1)]
  have ht : 0 < (1-x)^2+b := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')]
  let t := 2*(1-x)/((1-x)^2+b)
  have hr : t*((1-x)^2+b)=2*(1-x) := by
    unfold t
    field_simp
  have hh : 1 < t := (lt_div_iff₀ ht).2 (by linarith)
  have hz : 0 < t := by linarith
  refine ⟨t,hh,?_,inv_pos.mpr hz,?_,?_,inv_mul_cancel₀ hz.ne'⟩
  · linear_combination t * hr
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hh)
  · field_simp
    ring

theorem splitUnit (x : ℚ) (q : Pt → ℚ) (h : x^2 + (∑ i, q i ^ 2) < 1) :
    ∃ (a w : ℚ) (u : Pt → ℚ), 0 < w ∧ 0 < 1-w ∧ a^2 + (∑ i, u i^2) = 1 ∧
       (1-w) + w*a = x ∧ ∀ i, w*u i = q i := by
  obtain ⟨t,_,he,hw,hr,hx,ht⟩ :=
    secant x (∑ i, q i ^ 2) (sum_nonneg fun i _ => sq_nonneg _) h
  refine ⟨1+t*(x-1),t⁻¹,fun i => t*q i,hw,hr,?_,hx,?_⟩
  · simpa only [mul_pow,← mul_sum] using he
  · intro i
    rw [← mul_assoc,ht,one_mul]

end KumData.Orbit
