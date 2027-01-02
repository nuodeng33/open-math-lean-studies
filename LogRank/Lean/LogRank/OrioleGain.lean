module

public import LogRank.OrioleParam
public import LogRank.RillRecovery

/-! Pay the tail and the short test at every precision between one and the variable cap. -/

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


open Grade.DoubleMark.Strong (tolerance)
namespace Plan

variable (h : Plan z₀ n p s B k c)
include h

private theorem reserve_order (ha : a ≤ n) : (B:ℝ)^(16*a-4+1) ≤ c^k := by
  rw [h.base,← pow_mul]
  apply pow_le_pow_right₀ h.one
  rw [h.count,Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left _ (show 16*a-4+1 ≤ 16*n+1 by omega)).trans
    (large_size h.large).2

theorem dilation (ha : a ≤ n) :
    2*(k:ℝ) ≤ c^(n+2) ∧ (2*(k:ℝ)/c^(n+2))^k ≤ 1/(B:ℝ)^(16*a-4) := by
  have hc := zero_lt_one.trans_le h.one
  have h₀ := b_pos h.toParameters.lo
  refine ⟨h.room.trans (pow_le_pow_right₀ h.one (Nat.le_succ _)),?_⟩
  have ht : 2*(k:ℝ)/c^(n+2) ≤ 1/c := by
    rw [div_le_div_iff₀ (by positivity) hc,one_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right h.room hc.le
  apply (pow_le_pow_left₀ (by positivity) ht k).trans
  rw [div_pow,one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    ((pow_le_pow_right₀ (b_one h.toParameters.lo) (Nat.le_succ _)).trans (reserve_order h ha))

theorem tail (ha : a ≤ n) (hd : d+d+1 ≤ B) :
    ((d+d:ℕ):ℝ)+1 ≤ (1/(B:ℝ)^(16*a-4))^2 * (c^(2*k+1))^2 := by
  have h₀ := b_pos h.toParameters.lo
  have ht := (reserve_order h ha).trans (pow_le_pow_right₀ h.one (show k ≤ 2*k+1 by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ B)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ (b_one h.toParameters.lo) (by omega)

theorem short (ha₀ : 1 ≤ a) (hd : d+d+1 ≤ B) :
    normPrice d ^ 2 * slotCost (2*k) (B^a) ≤ (1/(B:ℝ)^(16*a-4))^2 := by
  have h₀ := b_pos h.toParameters.lo
  have hn : normPrice d ≤ (B:ℝ)^2 := by
    apply (Grade.budget_norm (by have := h.toParameters.small; omega : 3 ≤ B) hd).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.toParameters.lo) h₀.le
  have ht : (4:ℝ)^(2*k) ≤ B := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : 2*(2*k) ≤ 256*k)).trans h.pay
  rw [slotCost,inv_pow,← div_eq_mul_inv,← mul_div_assoc]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (normPrice_pos d).le hn _) ht
      (by positivity) (by positivity)) (by positivity)).trans
  rw [div_pow,one_pow,Nat.cast_pow,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_mul,← pow_succ,← pow_mul,← pow_add,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (b_one h.toParameters.lo) (by omega)

theorem correction_bound (g : X → Y → Bool) (hm : 10 ≤ m) (hma : 16*a ≤ m+3)
    (x : X) (y : Y) :
    |correction g B m x y| ≤ 1/(B:ℝ)^(16*a-4) := by
  have hp := b_pos h.toParameters.lo
  have ha : |2 * Paths.signed g x y| ≤ 2 := by
    cases he : g x y <;> norm_num [Paths.signed,he]
  rw [correction,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (B:ℝ)^m),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right
    (ha.trans (by exact_mod_cast h.toParameters.lo : (2:ℝ) ≤ B)) (by positivity)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (b_one h.toParameters.lo) (by omega)


end Plan

end LogRank.Oriole
