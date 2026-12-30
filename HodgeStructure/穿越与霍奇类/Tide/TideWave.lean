import TideSum

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem second_wave (p : ℚ) (x : Vec n) :
    (p^2+2) • x = (p • (p • x+wave x) - wave (p • x+wave x)) +
                    (shift 4 x + shift (-4) x) := by
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,wave,shift]
  rw [add_assoc j 2 2,add_assoc j 2 (-2),add_assoc j (-2) 2,add_assoc j (-2) (-2)]
  rw [add_neg_cancel,neg_add_cancel,add_zero,show (2:ZMod n)+2=4 by ring,show -(2:ZMod n)+ -2= -4 by ring]
  ring

theorem wave_cost {p : ℚ} (hp : 3 ≤ p) (x : Vec n) :
    p^2 * size x ≤ (p+2) * size (p • x+wave x) := by
  let z := p • x+wave x
  have h := size_add (p • z-wave z) (shift 4 x+shift (-4) x)
  rw [←second_wave p x,size_scale,abs_of_pos (by positivity)] at h
  have hm := size_sub (p • z) (wave z)
  rw [size_scale,abs_of_pos (show 0<p by linarith)] at hm
  have ht := size_add (shift 4 x) (shift (-4) x)
  rw [size_turn,size_turn] at ht
  change _ ≤ _ * size z
  linarith [size_wave z]

theorem weight_bound {p : ℚ} (hp : 3 ≤ p) (x : Vec n) :
    3*p^2 * size x ≤ 5 * size (weight p x) := by
  have hn : 0 ≤ p := by linarith
  have hm := mul_le_mul_of_nonneg_right (show 3*(p+2) ≤ 5*p by linarith) (size_pos (p • x+wave x))
  rw [weight,size_scale,abs_of_nonneg hn]
  linarith [wave_cost hp x]


theorem pressure_bound {p a : ℚ} (hp : 3 ≤ p) (ha : 3 ≤ a) (x : Vec n) :
    (3*a*p^2-20)*size x ≤ 5*size (pressure p a x) := by
  have hm := size_sub (pressure p a x) (lap x)
  have he : pressure p a x-lap x = a • weight p x := add_sub_cancel_left _ _
  have h0 : 0 ≤ a := by linarith
  rw [he,size_scale,abs_of_nonneg h0] at hm
  have hv := mul_le_mul_of_nonneg_left (weight_bound hp x) h0
  linarith [size_lap x]

theorem pressure_short {p a : ℚ} (hp : 3 ≤ p) (ha : 3 ≤ a) (x : Vec n)
    (hs : size (pressure p a x) ≤ a*(p^2+2*p)) : size x < 4 := by
  have hp9 : 9 ≤ p^2 := by nlinarith
  have h0 : 0 ≤ a := by linarith
  have hab : 27 ≤ a*p^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left (show 3*(p^2+2*p) ≤ 5*p^2 by nlinarith) h0
  by_contra! hk
  have hu := mul_le_mul_of_nonneg_left hk (show 0 ≤ 3*a*p^2-20 by linarith)
  linarith [pressure_bound hp ha x]

end
end ShortLevel
