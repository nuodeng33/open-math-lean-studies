module

public import LogRank.RillRunSchedule
public import LogRank.RillRecovery

/-! Verify the two variable exponents of the short inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

open Grade.DoubleMark.Strong (tolerance)
namespace Plan

variable (h : Plan n p s B k L c)
include h

private theorem reserve_order (ha : a ≤ n^2) : (B:ℝ)^(16*a-4+1) ≤ c^k := by
  rw [h.base,← pow_mul]
  apply pow_le_pow_right₀ h.one
  rw [h.count,Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left _ (show 16*a-4+1 ≤ 16*n^2+1 by omega)).trans
    (large_size h.large).2

theorem dilation (ha : a ≤ n^2) :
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

theorem tail (ha : a ≤ n^2) (hd : d+d+1 ≤ B) :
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

theorem tolerance_price (hd : d+d+1 ≤ B) (ha₀ : 1 ≤ a) :
    4^(2*k)*tolerance d (1/(B:ℝ)^(16*a-4)) ≤ 1/(B:ℝ)^(16*a-6) := by
  have hb := b_pos h.toParameters.lo
  have hd' : (d:ℝ)+1 ≤ B := by exact_mod_cast (show d+1 ≤ B by omega)
  have hh : Real.sqrt ((d:ℝ)+1) ≤ B := by
    rw [Real.sqrt_le_iff]
    rw [sq]
    exact ⟨hb.le,hd'.trans (le_mul_of_one_le_right hb.le (b_one h.toParameters.lo))⟩
  have ht : (4:ℝ)^(2*k)*8 ≤ B := by
    rw [show (4:ℝ) = 2^2 by norm_num,show (8:ℝ)=2^3 by norm_num,← pow_mul,← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by have := h.order;omega :
      2*(2*k)+3 ≤ 256*k)).trans h.pay
  rw [Grade.DoubleMark.Strong.tolerance,← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul ht hh (by positivity) hb.le)
    (by positivity : (0:ℝ) ≤ 1/(B:ℝ)^(16*a-4))).trans_eq
  rw [← sq,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    ← pow_add,one_mul,show 2+(16*a-6)=16*a-4 by omega]

theorem powers (hd : d+d+1 ≤ B) (hr : Rate n a b) :
    (1/(B:ℝ)^(16*a-4))^4 ≤ 1/(B:ℝ)^(4*b+1) ∧
    (4^(2*k)*tolerance d (1/(B:ℝ)^(16*a-4)))^(2*n-1) ≤ (1/(B:ℝ)^(4*b+2))^n := by
  have hb := b_pos h.toParameters.lo
  obtain ⟨ha₀,_,_,h₁,h₂⟩ := hr.bounds h.large
  constructor
  · rw [div_pow,one_pow,← pow_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (b_one h.toParameters.lo) h₁)
  apply (pow_le_pow_left₀ (by unfold Grade.DoubleMark.Strong.tolerance; positivity)
    (tolerance_price h hd ha₀) (2*n-1)).trans
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (b_one h.toParameters.lo) h₂)

theorem reserve (b : ℕ) :
    (2:ℝ)^(85*(2*k)) * (1/(B:ℝ)^(4*b+2)) ≤ 1/(B:ℝ)^(4*b+1) := by
  have hb := b_pos h.toParameters.lo
  have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 85*(2*k) ≤ 256*k by omega)).trans h.pay
  apply (mul_le_mul_of_nonneg_right hh (by positivity :
    0 ≤ 1/(B:ℝ)^(4*b+2))).trans_eq
  rw [pow_succ (B:ℝ) (4*b+1)]
  field_simp

theorem price_gain (b : ℕ) :
    (2:ℝ)^(128*(2*k)) * (1/(B:ℝ)^(4*b+1)) ≤ (1/((B:ℝ)^b)^2)^2 := by
  have hb := b_pos h.toParameters.lo
  rw [show 128*(2*k) = 256*k by omega]
  apply (mul_le_mul_of_nonneg_right h.pay (by positivity :
    (0:ℝ) ≤ 1/(B:ℝ)^(4*b+1))).trans_eq
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    one_mul,← pow_mul,← pow_mul,← pow_succ',show b*(2*2)+1=4*b+1 by omega]

theorem unscale (hr : Rate n a b) {x : ℝ} (hma : 16*a ≤ m+3) (hx : x ≤ 1/((B:ℝ)^b)^2) :
    ((B:ℝ)^m)^2*x ≤ ((B:ℝ)^(m-b))^2 := by
  have hp := b_pos h.toParameters.lo
  obtain ⟨ha,_,hba,_⟩ := hr.bounds h.large
  have hle : b ≤ m := by omega
  have he : (B:ℝ)^m = (B:ℝ)^(m-b) * (B:ℝ)^b := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [he,mul_pow,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end Plan

end LogRank.RillRun
