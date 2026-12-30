import TideFive
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem pressure_five (i : ZMod n) (p a z : ℚ) :
    pressure p a (spot i z) = spot (i-2) (a*(p*z)) + (spot (i-1) z +
      (spot i ((a*p^2-2)*z) + (spot (i+1) z + spot (i+2) (-(a*(p*z)))))) := by
  unfold pressure lap weight wave
  simp only [shift_spot,sub_neg_eq_add,smul_add,smul_sub,scale_spot]
  rw [show (a*p^2-2)*z = a*(p*(p*z))+ -(2*z) by ring,
    spot_add,spot_neg,spot_neg]
  abel

omit [NeZero n] in
theorem weight_five (i : ZMod n) (p z : ℚ) :
    weight p (spot i z) = spot (i-2) (p*z) + (spot (i-1) 0 +
      (spot i (p*(p*z)) + (spot (i+1) 0 + spot (i+2) (-(p*z))))) := by
  have he : ∀ j : ZMod n, spot j 0=0 := by intro j; funext a; simp [spot]
  simp only [weight,wave,shift_spot,sub_neg_eq_add,smul_add,smul_sub,
    scale_spot,spot_neg,he]
  abel

theorem mass_pressure (hn : 5 ≤ n) {p a : ℚ} (hp : 3 ≤ p) (ha : 2 ≤ a)
    {x : Vec n} (hx : atom x) :
    size (pressure p a x) = a*(p^2+2*p) := by
  obtain ⟨i,z,hz,rfl⟩ := spot_atom hx
  have hz1 : |z|=1 := by rcases hz with rfl|rfl <;> norm_num
  have hh : 0 ≤ a*p^2-2 := by
    have : 9 ≤ p^2 := by nlinarith
    nlinarith
  rw [pressure_five,five_cost hn,abs_neg]
  simp only [abs_mul,hz1,abs_of_nonneg hh,abs_of_nonneg (by linarith : 0 ≤ a),
    abs_of_nonneg (by linarith : 0 ≤ p)]
  ring

theorem mass_weight (hn : 5 ≤ n) {p : ℚ} (hp : 3 ≤ p) {x : Vec n} (hx : atom x) :
    size (weight p x)=p^2+2*p := by
  obtain ⟨i,z,hz,rfl⟩ := spot_atom hx
  have hz1 : |z|=1 := by rcases hz with rfl|rfl <;> norm_num
  rw [weight_five,five_cost hn,abs_neg]
  simp only [abs_mul,hz1,abs_zero,abs_of_nonneg (by linarith : 0 ≤ p)]
  ring

end
end ShortLevel
