import MAISO4Radix
/-! # Reading and comparing packed polynomial coefficients -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack
open Finset

section
variable {α : Type} [Fintype α]

def coeff (m : α → Ex) (c : α → ℕ) (k : ℕ) :=
  ∑ j, if (m j).idx = k then c j else 0

theorem coeff_le (m : α → Ex) (c : α → ℕ) (i : ℕ) :
    coeff m c i ≤ ∑ j, c j := by
  exact sum_le_sum fun j _ => by split <;> simp

theorem digits (m : α → Ex) (c : α → ℕ) (hw : ∑ j, c j ≤ Wd) (i : ℕ) :
    ∃ lo hi, 8*lo ≤ B^i ∧ lo ≤ mask i ∧
      (∑ j, c j * B^(m j).idx) = lo + coeff m c i * B^i + hi * B^(i+1) := by
  let lo : ℕ := ∑ j, if (m j).idx < i then c j * B^(m j).idx else 0
  let hi : ℕ := ∑ j, if i < (m j).idx then c j * B^((m j).idx-(i+1)) else 0
  refine ⟨lo,hi,?_,?_,?_⟩
  · cases i with
    | zero => simp [lo]
    | succ i =>
      have h : lo ≤ Wd*B^i := by
        refine le_trans ?_ (Nat.mul_le_mul_right (B^i) hw)
        rw [sum_mul]
        exact sum_le_sum fun j _ => by
          split
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := guard; omega) (by omega))
          · simp
      rw [pow_succ, Nat.mul_comm (B^i)]
      nth_rw 1 [←guard.2.1]
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 h
  · cases i with
    | zero => simp [lo]
    | succ i =>
      have h : lo ≤ Wd*B^i := by
        refine le_trans ?_ (Nat.mul_le_mul_right (B^i) hw)
        rw [sum_mul]
        exact sum_le_sum fun j _ => by
          split
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := guard; omega) (by omega))
          · simp
      rw [mask_succ]
      exact h.trans (le_add_left (Nat.mul_le_mul_right _ (by have := guard; omega)))
  · unfold lo coeff hi
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (m j).idx i with ht|ht|ht
    · simp [ht,ht.ne,not_lt.mpr ht.le]
    · simp [ht]
    · simp only [not_lt.mpr ht.le,if_false,ht.ne',zero_mul,zero_add,ht,if_true,mul_assoc,
        ←pow_add,Nat.sub_add_cancel ht]

def decode (i : ℕ) : Ex :=
  ⟨20 - (i%21 + (i/21)%21 + i/441),i%21,(i/21)%21,i/441⟩

theorem decode_eq (m : Ex) (h : m.deg = 20) : decode m.idx = m := by
  have hs := h
  unfold Ex.deg at hs
  have he : m.idx/21 = m.c + 21*m.d := by unfold Ex.deg at h; unfold Ex.idx; omega
  have hf : m.idx/441 = m.d := by unfold Ex.deg at h; unfold Ex.idx; omega
  have hb : m.idx%21 = m.b := by unfold Ex.idx;omega
  have hc : (m.idx/21)%21 = m.c := by rw [he]; omega
  rw [decode,hb,hc,hf]
  cases m; simp [Ex.deg] at *; omega

theorem read_value (m : α → Ex) (c : α → ℕ) (h : ∀ j, (m j).deg = 20) :
    (∑ j, (c j : ℝ)*(m j).val x y z w) =
      ∑ k ∈ range 8821, (coeff m c k:ℝ)*(decode k).val x y z w := by
  simp only [coeff,Nat.cast_sum,apply_ite (Nat.cast (R := ℝ)),Nat.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp [mem_range,Ex.bound (h i),decode_eq _ (h i)]

end
end Pack

end
end MAIS.O4.Dense
