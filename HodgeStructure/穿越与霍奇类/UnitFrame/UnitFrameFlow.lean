import UnitFrameSphere

noncomputable section
namespace UnitChart
variable (s a : ℝ)

/-- Derivatives in the parameter t with s = tanh(t). -/
def deltaP := (1-s^2) * ((1+a^2)*gap s a -
    s*(1+a^2)*(2*s*a^2)) / (gap s a)^2
def deltaQ := (1-s^2) * ((-2*s*a)*gap s a -
    a*(1-s^2)*(2*s*a^2)) / (gap s a)^2

theorem radial : deltaP s a = 1 - p s a ^ 2 + q s a ^ 2 := by
  have h := gapPos s a
  unfold deltaP p q
  field_simp
  unfold gap
  ring

theorem coupled : deltaQ s a = -2 * p s a * q s a := by
  have h := gapPos s a
  unfold deltaQ p q
  field_simp
  unfold gap
  ring

theorem rate : 2*s + (1-s^2)*(2*s*a^2)/gap s a = 2*p s a := by
  have h := gapPos s a
  unfold p
  field_simp
  unfold gap
  ring

theorem rateScale (n : ℕ) :
    (n:ℝ) * (2*s + (1-s^2)*(2*s*a^2)/gap s a) = (2*n:ℝ)*p s a := by
  rw [rate]; ring

theorem renorm (n : ℕ) (h : s^2 < 1) :
    (gap s a/(1-s^2))^n = ((1+s^2)/(1-s^2))^n *
          (gap s a / (1+s^2))^n := by
  have ht : 0 < 1-s^2 := sub_pos.mpr h
  rw [← mul_pow]
  congr 1
  field_simp

theorem sphericalTransport (n : ℕ) (h : s^2 < 1) :
    ((1+a^2)⁻¹)^n * (gap s a/(1-s^2))^n =
      ((1+s^2)/(1-s^2))^n * ((1+radius s a)⁻¹)^n ∧
    height (radius s a) = rho s * height (a^2) ∧
    2*q s a/(1+radius s a) = rho s * (2*a/(1+a^2)) ∧
    2*p s a/(1+radius s a) = beta s := by
  refine ⟨?_,north s a,positivePart s a,negativePart s a⟩
  rw [renorm s a n h,weightShift]
  ring

end UnitChart
