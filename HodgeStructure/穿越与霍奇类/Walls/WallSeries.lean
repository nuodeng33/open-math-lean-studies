import WallPell
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
open PowerSeries
namespace FourTests
abbrev PS := PowerSeries ℂ

def number : Wall → ℂ
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 4

def cut (t y : PS) (j : Wall) := y - C (number j)*t

def mark (t y : PS) (h : Wall) : PS := ∏ i ∈ Finset.univ.erase h, cut t y i

theorem num_inj : Function.Injective number := by
  intro i j hab
  cases i <;> cases j <;> first | rfl | norm_num [number] at hab

theorem cut_coeff {e : ℕ} {t y : PS} (i : Wall) :
    coeff e (cut t y i) = coeff e y - number i * coeff e t := by
  rw [cut, map_sub, coeff_C_mul]

theorem mark_size (h : Wall) : (Finset.univ.erase h).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ h)]
  decide

theorem pick_mark {e : ℕ} {t : PS} (ht : t.order = ↑e) (y : PS) :
    ∃ h : Wall, (mark t y h).order ≤ ↑(3*e) := by
  have he := (order_eq_nat.mp ht).1
  have hh : ∃ h : Wall, ∀ i ≠ h, coeff e (cut t y i) ≠ 0 := by
    by_cases h : ∃ j, coeff e (cut t y j) = 0
    · obtain ⟨j,hj⟩ := h
      refine ⟨j, fun i hi hh' => hi (num_inj ?_)⟩
      rw [cut_coeff, sub_eq_zero] at hj hh'
      exact mul_right_cancel₀ he (hh'.symm.trans hj)
    · exact ⟨.a, fun i _ he' => h ⟨i,he'⟩⟩
  obtain ⟨h,hh⟩ := hh
  refine ⟨h, ?_⟩
  rw [mark, order_prod]
  calc
    _ ≤ ∑ _i ∈ Finset.univ.erase h, (e : ℕ∞) :=
      Finset.sum_le_sum fun i hi => order_le e (hh i (Finset.mem_erase.mp hi).1)
    _ = _ := by rw [Finset.sum_const, mark_size, nsmul_eq_mul, Nat.cast_mul]

theorem own_mark {e : ℕ} {t : PS} (ht : t.order = ↑e) (h : Wall) :
    (mark t (C (number h)*t) h).order = ↑(3*e) := by
  rw [mark, order_prod]
  calc
    _ = ∑ _i ∈ Finset.univ.erase h, (e : ℕ∞) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      apply order_eq_nat.mpr
      constructor
      · rw [cut_coeff, coeff_C_mul, sub_ne_zero]
        intro he
        exact (Finset.mem_erase.mp hi).1 (num_inj
          (mul_right_cancel₀ (order_eq_nat.mp ht).1 he.symm))
      · intro j hj
        rw [cut_coeff, coeff_C_mul, (order_eq_nat.mp ht).2 j hj, mul_zero, mul_zero, sub_zero]
    _ = _ := by rw [Finset.sum_const, mark_size, nsmul_eq_mul, Nat.cast_mul]

theorem other_mark (t : PS) {i h : Wall} (hi : i ≠ h) :
    mark t (C (number h)*t) i = 0 := by
  unfold mark
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ h⟩)
  simp [cut]

theorem pwr {f : PS} {v : ℕ} (h : f.order = ↑v) (k : ℕ) :
    (f^k).order = ↑(k*v) := by rw [order_pow, h, nsmul_eq_mul, Nat.cast_mul]

theorem gate {e : ℕ} {t : PS} (ht : t.order = ↑e) {v : PS}
    (h : v.order ≠ ↑(5*e)) : ((t^5-v)^17).order ≤ ↑(85*e) := by
  have hv : (t^5).order ≠ (-v).order := by rw [pwr ht, order_neg]; exact h.symm
  rw [sub_eq_add_neg, order_pow, order_add_of_order_ne _ _ hv, pwr ht, nsmul_eq_mul]
  calc
    _ ≤ (17 : ℕ∞) * ↑(5*e) := mul_le_mul_right (min_le_left _ _) _
    _ = _ := by norm_cast; omega

end FourTests
