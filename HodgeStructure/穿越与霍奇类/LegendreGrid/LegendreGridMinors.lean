import LegendreGridCodes

namespace LegendreGrid

open Matrix

variable {p : ℕ} [Fact p.Prime] {q : ℤ} {y z : ZMod p → ℤ}

theorem same_nat {a : ℕ} (i : Fin p) (h : a < p) :
    pos p i = (a : ZMod p) ↔ i.val = a := by
  rw [← (ZMod.val_injective p).eq_iff, pos_val, ZMod.val_natCast_of_lt h]

theorem top_corner (h : ringChar (ZMod p) ≠ 2)
    (hy : first (ZMod p) *ᵥ y = (2 * q) • (1 : Matrix (ZMod p) (ZMod p) ℤ).col 0)
    (hz : first (ZMod p) *ᵥ z = (2 * q) • (1 : Matrix (ZMod p) (ZMod p) ℤ).col 1)
    (i j : Fin p) (hij : j ≤ i) :
    short y z i j = if i = j then (if j.val < 2 then 2 * q else 4) else 0 := by
  rw [short_col]
  have ji : j.val ≤ i.val := hij
  by_cases h0 : j.val = 0
  · have hi := same_nat i (show 0 < p by omega)
    rw [Nat.cast_zero] at hi
    rw [ite_eq_left h0, hy, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.one_apply]
    simp only [hi, Fin.ext_iff, h0, mul_ite, mul_one, mul_zero]
    norm_num
  rw [ite_eq_right h0]
  by_cases h1 : j.val = 1
  · have hi := same_nat i (show 1 < p by omega)
    rw [Nat.cast_one] at hi
    rw [ite_eq_left h1, hz, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.one_apply]
    simp only [hi, Fin.ext_iff, h1, mul_ite, mul_one, mul_zero]
    norm_num
  have h2 : 2 ≤ j.val := by omega
  have ha := same_nat i (show j.val - 2 < p by omega)
  have hb := same_nat i (show j.val - 2 + 1 < p by omega)
  have hc := same_nat i (show j.val - 2 + 1 + 1 < p by omega)
  rw [Nat.cast_add, Nat.cast_one] at hb
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [ite_eq_right h1, mate_col h]
  simp only [ha, hb, hc, Fin.ext_iff]
  simp only [show j.val - 2 + 1 + 1 = j.val by omega,
    ite_eq_right (show i.val ≠ j.val - 2 by omega),
    ite_eq_right (show i.val ≠ j.val - 2 + 1 by omega), ite_eq_right (not_lt.mpr h2)]
  simp

end LegendreGrid
