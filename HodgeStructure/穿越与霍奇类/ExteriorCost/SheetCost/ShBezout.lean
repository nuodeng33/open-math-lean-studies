import ShCases
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
open Finset Classical
namespace Sheet

def mono (j a b c : ℕ) (N k : ℚ) :=
  if a+b=j ∧ (j-a)+c=j ∧ (j-b)+(j-c)=j then
    (j.choose a : ℚ) * j.choose b * j.choose c * N^a * k^(j-a) * N^b * k^(j-b)
  else 0

def count (j : ℕ) (N k : ℚ) :=
  ∑ a ∈ range (j+1), ∑ b ∈ range (j+1), ∑ c ∈ range (j+1), mono j a b c N k

def cube (j : ℕ) := ∑ a ∈ range (j+1), (j.choose a : ℚ)^3

theorem one_slice (j a : ℕ) (ha : a ≤ j) (N k : ℚ) :
    (∑ b ∈ range (j+1), ∑ c ∈ range (j+1), mono j a b c N k) =
       N^j*k^j*(j.choose a : ℚ)^3 := by
  rw [sum_eq_single_of_mem (j-a) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · have h : a+(j-a)=j ∧ (j-a)+a=j ∧ (j-(j-a))+(j-a)=j := by omega
      rw [mono,ite_eq_left h,Nat.choose_symm ha,Nat.sub_sub_self ha]
      conv_rhs =>
        rw [← Nat.add_sub_of_le ha,pow_add,pow_add]
      rw [Nat.add_sub_of_le ha]
      ring
    · intro c _ ne
      rw [mono,ite_eq_right (by omega)]
  · intro b _ ne
    apply sum_eq_zero
    intro c _
    rw [mono,ite_eq_right (by omega)]

theorem count_eq (j : ℕ) (N k : ℚ) :
    count j N k = N^j * k^j * cube j := by
  unfold count cube
  rw [mul_sum]
  exact sum_congr rfl fun a ha => one_slice j a (Nat.lt_succ_iff.mp (mem_range.mp ha)) N k

theorem lower {m N k u v : ℚ} (j : ℕ) (hu : 0 < u)
    (area : m*u ≤ v*count j N k) :
    m ≤ (v*k^j*cube j/u)*N^j := by
  rw [count_eq] at area
  rw [div_mul_eq_mul_div,le_div_iff₀ hu]
  linarith

end Sheet
