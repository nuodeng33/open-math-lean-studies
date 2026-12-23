module

public import StructureCompetition.PrefixFamilies.UpperRows
public import Mathlib.Tactic.Linarith

/-! PREFIX-CONTACT §3, equation (2). The correction is fixed by the upper rows. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

structure Correction (s : ℕ) (W n D : ℝ[X]) : Prop where
  main : W.Monic
  degree : W.natDegree = s
  unit : n.Monic
  six : n.natDegree = 6
  short : D.natDegree ≤ 12-s
  rows : ∀ i, s ≤ i → 2*(W*D).coeff i = (n^2).coeff i

variable {s : ℕ} {W M Y N B n D : ℝ[X]}

theorem correction (h : RootAtInfinity s Y W) (ms : M.Monic)
    (md : M.natDegree = s) (lower : 10 ≤ s) (upper : s ≤ 12)
    (hn : N.natDegree ≤ 6) (hb : B.natDegree ≤ 6)
    (eq : Y = M^2-N^2+B) (ha : N.coeff 6 ≠ 0) :
    Correction s W (scaledArm N (N.coeff 6)) (scaledRoot M W (N.coeff 6)) := by
  obtain ⟨mn,dn⟩ := arm_unit hn ha
  have cap := difference_cap h ms md upper hn hb eq
  exact ⟨h.monic,h.degree,mn,dn,(natDegree_C_mul_le ..).trans cap,
    scaled_compare h ms md lower upper hn hb eq _⟩

theorem Correction.high (h : Correction s W n D) (hi : s ≤ 12) :
    D.coeff (12-s) = 1/2 := by
  have r := h.rows 12 hi
  rw [power_head h.main h.degree h.short hi,(six_square_rows h.unit h.six).1] at r
  linarith

theorem Correction.twelve (h : Correction 12 W n D) : D = C (1/2) := by
  rw [eq_C_of_natDegree_eq_zero (show D.natDegree = 0 by have := h.short;omega)]
  exact congrArg C (h.high le_rfl)

theorem Correction.eleven (h : Correction 11 W n D) :
    D = C (1/2)*X + C (n.coeff 5 - W.coeff 10/2) := by
  have cap : D.natDegree ≤ 1 := h.short
  have top : D.coeff 1 = 1/2 := h.high (by decide)
  have line := h.rows 11 le_rfl
  rw [eleven_cross h.main h.degree cap,top,(six_square_rows h.unit h.six).2.1] at line
  have low : D.coeff 0 = n.coeff 5 - W.coeff 10/2 := by linarith
  rw [D.as_sum_range_C_mul_X_pow' (show D.natDegree < 2 by omega)]
  simp [Finset.sum_range_succ,low,top,add_comm]

theorem Correction.ten (h : Correction 10 W n D) :
    D = C (1/2)*X^2 + C (n.coeff 5-W.coeff 9/2)*X +
      C (n.coeff 4+((n.coeff 5-W.coeff 9)^2-W.coeff 8)/2) := by
  have cap : D.natDegree ≤ 2 := h.short
  have top : D.coeff 2 = 1/2 := h.high (by decide)
  obtain ⟨a,b⟩ := ten_cross h.main h.degree cap
  obtain ⟨_,c,d⟩ := six_square_rows h.unit h.six
  have line := h.rows 11 (by decide)
  rw [a,c,top] at line
  have mid : D.coeff 1 = n.coeff 5-W.coeff 9/2 := by linarith
  have k := h.rows 10 le_rfl
  rw [b,d,mid,top] at k
  have low : D.coeff 0 = n.coeff 4+((n.coeff 5-W.coeff 9)^2-W.coeff 8)/2 := by
    linarith only [k]
  rw [D.as_sum_range_C_mul_X_pow' (show D.natDegree < 3 by omega)]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,
    pow_one,mul_one,low,mid,top]
  ring

end
end StructureCompetition.PrefixFamilies
