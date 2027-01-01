import FermatLanePencil

namespace FermatLane

variable {K : Type*} [Field K]

theorem conic_line {a b c u r t : K} (hu : u^2 + co0 a b c = 0)
    (hr : (co2 a b c + t^2)*r = -(2*u*t + co1 a b c)) :
    (u+t*r)^2 + p11 a b c r = 0 := by
  rw [newton]
  linear_combination hu + r*hr

theorem conic_point {a b c u t : K} (hu : u^2 + co0 a b c = 0)
    (hn : co2 a b c+t^2 ≠ 0) (hg : 2*u*t + co1 a b c ≠ 0) :
    ∃ x y, x ≠ 0 ∧ y^2 + p11 a b c x = 0 ∧ (y-u)/x = t := by
  let r := -(2*u*t+co1 a b c) / (co2 a b c+t^2)
  have hr : (co2 a b c + t^2)*r = -(2*u*t + co1 a b c) := by
    unfold r
    rw [mul_comm, div_mul_cancel₀ _ hn]
  have hz : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg) hn
  exact ⟨r,u+t*r,hz,conic_line hu hr,by rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hz]⟩

theorem cover_weights :
    ([1,31,81,91,71] : List ℕ).Nodup ∧
    (∀ a ∈ ([1,31,81,91,71] : List ℕ), a%10 = 1) ∧
    1+31+81+91+71+55 = (3*110 : ℕ) ∧ 55*2 = (110 : ℕ) := by decide +kernel

end FermatLane
