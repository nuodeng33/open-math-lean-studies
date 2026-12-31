import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace OddSource

open Real

noncomputable def phase (x : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * π * Complex.I * x)) (Complex.exp_ne_zero _)

theorem phaseAdd (x y : ℂ) : phase (x + y) = phase x * phase y := by
  apply Units.ext
  change Complex.exp (_ * (x + y)) = Complex.exp (_ * x) * Complex.exp (_ * y)
  rw [mul_add, Complex.exp_add]

theorem phaseZero : phase 0 = 1 := by
  apply Units.ext
  simp [phase]

theorem phaseOne : phase 1 = 1 := by
  apply Units.ext
  simp [phase, Complex.exp_two_pi_mul_I]

theorem phaseSame {x y : ℂ} (h : x + y = 0 ∨ x + y = 1) :
    phase x = (phase y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← phaseAdd]
  rcases h with h|h
  · rw [h, phaseZero]
  · rw [h, phaseOne]

theorem phaseCount {a b : ℕ} (ha : a ≠ 0) {x : ℂ} (h : (a : ℂ) * x = b)
    (hx : phase x = 1) : a ∣ b := by
  have hz : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have he : Complex.exp (2 * π * Complex.I * x) = 1 := congrArg Units.val hx
  apply (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff ha).mp
  rw [← h, mul_comm (a : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hz]
  exact he

theorem phasePower {ι : Type*} [Fintype ι] {x : ι → ℂ} (h : ∑ i, x i = 0)
    {c : ℂˣ} (hc : ∀ i, phase (x i) = c) : c ^ Fintype.card ι = 1 := by
  have hh : (∏ i, phase (x i)) = 1 := by
    apply Units.ext
    change (Units.coeHom ℂ) (∏ i, phase (x i)) = 1
    rw [map_prod]
    change (∏ i, Complex.exp (2 * π * Complex.I * x i)) = 1
    rw [← Complex.exp_sum, ← Finset.mul_sum, h, mul_zero, Complex.exp_zero]
  simpa only [hc, Finset.prod_const, Finset.card_univ] using hh

end OddSource
