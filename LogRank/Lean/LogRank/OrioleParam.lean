module

public import LogRank.OriolePlan

/-! The new period and height keep enough space for every degree and alphabet update. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


theorem large_size (hn : 8 ≤ n) : rounds n ≤ size n ∧ n*(16*n+1) ≤ size n := by
  have h := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n
  unfold size rounds
  constructor
  · omega
  nlinarith only [h,hn]

theorem capacity_le (n : ℕ) : capacity n ≤ size n := by
  unfold capacity size
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)

namespace Plan
variable (h : Plan z₀ n p s B k c)
include h

theorem large : 8 ≤ n := h.stage.trans
  ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans_eq h.exactRoot.symm)

theorem many_steps : 4*n ≤ p :=
  le_trans (by omega : 4*n ≤ 4096*n) (Nat.lt_two_pow_self.le.trans h.many)

theorem order : 1 ≤ k := by
  rw [h.count]
  have := h.large
  have := h.toParameters.pos
  unfold size
  exact Nat.succ_le_of_lt (by positivity)

theorem span : rounds n*p ≤ k := by
  rw [h.count]
  exact Nat.mul_le_mul_right _ (large_size h.large).1

theorem floor : 1000 ≤ c :=
  le_trans (by norm_num : (1000:ℝ) ≤ 2^10)
    ((pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 6400)).trans h.high)

theorem one : 1 ≤ c := (by norm_num : (1:ℝ) ≤ 1000).trans h.floor

theorem base : (B:ℝ) = c^(n*p) := by rw [pow_mul,h.root,h.power,Nat.cast_pow]

theorem pay : (2:ℝ)^(256*k) ≤ B := by exact_mod_cast h.price

theorem cap : 2*k+1034 ≤ B := by
  have hn := h.large
  have hp := h.toParameters.pos
  have hk : 8 ≤ k := by
    rw [h.count]
    exact (hn.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n)).trans
      ((Nat.le_mul_of_pos_left (n^2) (by decide : 0 < 512)).trans (Nat.le_mul_of_pos_right _ hp))
  exact le_trans (by omega : 2*k+1034 ≤ 256*k) (Nat.lt_two_pow_self.le.trans h.price)

theorem length (hj : j ≤ rounds n*p) :
    lastLength j k + lastLength j k + 1 ≤ B := by
  have hm := hj.trans h.span
  have hk := h.order
  rw [length_eq]
  have ht : 4^j*k ≤ 2^(2*j+k) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have hr : 2^(2*j+k+2) ≤ B :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans h.price
  rw [pow_add] at hr
  have hl : 1 ≤ 2^(2*j+k) := Nat.one_le_pow _ _ (by decide)
  omega

theorem calls (hj : j ≤ rounds n*p) : 2*k*j ≤ B := by
  have hm := hj.trans h.span
  have hk := h.order
  have ht : 2*k*j ≤ 2^1*2^k*2^k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      (hm.trans Nat.lt_two_pow_self.le)
  rw [← pow_add,← pow_add] at ht
  exact ht.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans h.price)

end Plan

end LogRank.Oriole
