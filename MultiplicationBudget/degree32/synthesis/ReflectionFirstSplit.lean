import Mathlib.Tactic

namespace MF25.ReflectionFirstSplit

variable {F : Type*} [Field F] [CharZero F]

theorem first_split (k C D E M I U R P7 s q tK : F)
    (hR : 3 * R = -8) (hD : D = k * (C - k ^ 2)) (hI : I = -E - k * D - M * C)
    (hq : 2 * R * (k * I - U - 2 * s) + q * (k ^ 3 + D - C * k) = 0)
    (h7 : P7 = -2 * (-C * M * k - C * k ^ 3 - E * k - U + k ^ 5))
    (hs : 2 * R * s = P7) (ht : tK - 3 * s + k * I - U = 0) :
    U = k * I ∧ P7 = 0 ∧ s = 0 ∧ tK = 0 := by
  have hn : 2 * R ≠ 0 := by
    apply mul_ne_zero two_ne_zero
    intro hz
    rw [hz] at hR
    norm_num at hR
  have hcancel : k ^ 3 + D - C * k = 0 := by rw [hD]; ring
  rw [hcancel, mul_zero, add_zero] at hq
  have hrel := (mul_eq_zero.mp hq).resolve_left hn
  have hu : U = k * I - 2 * s := by linear_combination -hrel
  have hp : P7 = -4 * s := by
    rw [h7, hu, hI, hD]
    ring
  rw [hp] at hs
  have hsz : s = 0 := by linear_combination (2 * s * hR - 3 * hs) / 4
  simp only [hsz, mul_zero, sub_zero] at hu hp
  exact ⟨hu, hp, hsz, by simpa [hsz, hu] using ht⟩

theorem sixth_relation (R k P8 P6 P5 P3 : F) (hR : 3 * R = -8)
    (he : (R + 5) * (2 * k * P8 - P6) + k * P5 - P3 = 0)
    (hf : k * P5 - P3 = P6 - 2 * k * P8) :
    P6 = 2 * k * P8 := by
  linear_combination ((2 * k * P8 - P6) * hR - 3 * he + 3 * hf) / 4

#print axioms first_split
#print axioms sixth_relation

end MF25.ReflectionFirstSplit
