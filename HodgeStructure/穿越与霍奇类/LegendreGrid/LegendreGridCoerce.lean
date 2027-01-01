import LegendreGridScale

namespace LegendreGrid

open Matrix

variable {F : Type*} [Fintype F] [DecidableEq F] [Field F]

theorem volume (h : ringChar F ≠ 2) (hp : 18 ≤ (Fintype.card F : ℤ)) :
    ((Fintype.card F : ℤ) - 18) ^ Fintype.card F ≤
      2 ^ Fintype.card F * ((first F).det * (1 + (Fintype.card F : ℤ))) ^ 2 := by
  obtain ⟨A, B, C, he, hq⟩ := lower_matrix h
  rw [← he]
  exact matrix_bound hp hq

theorem regular (h : ringChar F ≠ 2) (hp : 18 < (Fintype.card F : ℤ)) :
    (first F).det ≠ 0 := by
  intro he
  have ht := volume h hp.le
  have hx := pow_pos (sub_pos.mpr hp) (Fintype.card F)
  rw [he, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at ht
  exact not_le.mpr hx ht
end LegendreGrid
