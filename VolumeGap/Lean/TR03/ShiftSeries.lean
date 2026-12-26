module

public import TR03.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Auxiliary coefficient sequences for a uniform additive shift. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03.Shift
open Finset

variable {ι : Type*} {s : Finset ι} {l : ι → ℝ} {a : ι} {d : ℝ} {k : ℕ}

/-- Coefficient of degree j in the product of the elementary generating
polynomial on s and the formal factor (1 - d z)⁻ʳ. -/
def coeff (s : Finset ι) (l : ι → ℝ) (d : ℝ) (r j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), elem s (j-i) l * ((Nat.multichoose r i : ℝ) * d^i)

@[simp] theorem degree_zero (s : Finset ι) (l : ι → ℝ) (d : ℝ) (r : ℕ) :
    coeff s l d r 0 = 1 := by
  simp [coeff]

@[simp] theorem empty (l : ι → ℝ) (d : ℝ) (r j : ℕ) :
    coeff ∅ l d r j = (Nat.multichoose r j : ℝ) * d^j := by
  unfold coeff
  rw [sum_range_succ]
  have h (i : ℕ) (hi : i ∈ range j) : elem ∅ (j-i) l = 0 := by
    rw [mem_range] at hi
    rw [show j-i = (j-i-1)+1 by omega,empty_elem_succ]
  rw [sum_eq_zero (fun i hi => by rw [h i hi,zero_mul]),Nat.sub_self,elem_zero,one_mul,zero_add]

@[simp] theorem zero_exp (s : Finset ι) (l : ι → ℝ) (d : ℝ) (j : ℕ) :
    coeff s l d 0 j = elem s j l := by
  unfold coeff
  rw [sum_range_succ']
  simp

theorem exponent_step (s : Finset ι) (l : ι → ℝ) (d : ℝ) (r j : ℕ) :
    coeff s l d (r+1) (j+1) = coeff s l d r (j+1) + d * coeff s l d (r+1) j := by
  unfold coeff
  rw [sum_range_succ',sum_range_succ' (fun i =>
    elem s (j+1-i) l * ((Nat.multichoose r i : ℝ) * d^i)),mul_sum,
    add_right_comm,← sum_add_distrib]
  simp only [Nat.multichoose_zero_right]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.multichoose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

theorem insert_coeff [DecidableEq ι] (ha : a ∉ s) (l : ι → ℝ) (d : ℝ) (r j : ℕ) :
    coeff (insert a s) l d r (j+1) = coeff s l d r (j+1) + l a * coeff s l d r j := by
  unfold coeff
  rw [sum_range_succ, sum_range_succ (fun i =>
    elem s (j+1-i) l * ((Nat.multichoose r i : ℝ) * d^i)),mul_sum,add_right_comm,
    ← sum_add_distrib]
  simp only [Nat.sub_self,elem_zero]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show j+1-i = j-i+1 by omega,elem_insert ha]
  ring

/-- In degree j, exponent |s|+1-j computes the shift exactly. -/
theorem at_degree (s : Finset ι) (l : ι → ℝ) (d : ℝ) (r j : ℕ) (hr : r+j = s.card+1) :
    coeff s l d r j = elem s j (fun i => l i+d) := by
  classical
  induction s using Finset.induction_on generalizing r j with
  | empty =>
    rw [card_empty] at hr
    cases j with
    | zero => rw [degree_zero,elem_zero]
    | succ j =>
      have h : r = 0 := by omega
      rw [h,zero_exp,empty_elem_succ,empty_elem_succ]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hr
    cases j with
    | zero => rw [degree_zero,elem_zero]
    | succ j =>
      cases r with
      | zero =>
        have h : powersetCard (j+1) (insert a s) = ∅ := by
          rw [← not_nonempty_iff_eq_empty,powersetCard_nonempty,card_insert_of_notMem ha]
          omega
        rw [zero_exp,elem,elem,h,sum_empty,sum_empty]
      | succ r =>
        rw [insert_coeff ha,exponent_step,ih r (j+1) (by omega),ih (r+1) j (by omega),
          elem_insert ha]
        ring

theorem binom_le {i : ℕ} (hk : 2 ≤ k) (hi : i ≤ k+1) :
    (Nat.multichoose (k+1) i : ℝ) ≤ (5/2 : ℝ) * Nat.multichoose k i := by
  have h : k+i-1+1=k+i := by omega
  have he := Nat.choose_mul_succ_eq (k+i-1) i
  rw [h,show k+i-i = k by omega] at he
  have he' : ((k+i-1).choose i : ℝ) * ((k:ℝ)+i) = ((k+i).choose i : ℝ) * k := by
    exact_mod_cast he
  rw [Nat.multichoose_eq,Nat.multichoose_eq,show k+1+i-1 = k+i by omega]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hi' : (i:ℝ) ≤ k+1 := by exact_mod_cast hi
  apply le_of_mul_le_mul_right _ (by linarith only [hk'] : (0:ℝ)<k)
  rw [← he',mul_assoc]
  have hb : 0 ≤ ((k+i-1).choose i : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (by linarith : (k:ℝ)+i ≤ (5/2:ℝ)*k) hb]

theorem top_bound (s : Finset ι) (hl : Positive l) (hd : 0 ≤ d) (hk : 2 ≤ k) :
    coeff s l d (k+1) (k+1) ≤ (5/2:ℝ) * coeff s l d k (k+1) := by
  rw [coeff,coeff,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_left_comm (5/2 : ℝ),← mul_assoc (5/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (binom_le hk (by omega : i ≤ k+1)) (pow_nonneg hd i))
    (elem_nonneg (fun i _ => (hl i).le) _)

end TR03.Shift
