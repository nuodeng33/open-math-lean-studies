module

public import LogRank.SlopeBase

/-! Reuse the same geometric dilation at each precision. The tolerance
in the slot measurement is squared, and the final gain comes from the
seventh power of its fourth root. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope.Fit

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y : Type} {d k p m s B a : ℕ} {c : ℝ}
set_option exponentiation.threshold 66000

theorem fourth (B a : ℕ) :
    1/(B:ℝ)^(16*a-4) = (1/(B:ℝ)^(4*a-1))^4 := by
  rw [div_pow,one_pow,← pow_mul,show (4*a-1)*4 = 16*a-4 by omega]

variable (h : Settings p s B k c)
include h

private theorem reserve (ha : a ≤ 470) : (B:ℝ)^(16*a-4+1) ≤ c^k := by
  rw [h.base,← pow_mul]
  have he : 16*a-4+1 ≤ 8000 := by omega
  apply pow_le_pow_right₀ h.one
  exact (Nat.mul_le_mul_left (1000*p) he).trans (by have := h.budget; omega)

theorem scale (ha : a ≤ 470) :
    2*(k:ℝ) ≤ c^1002 ∧ (2*(k:ℝ)/c^1002)^k ≤ 1/(B:ℝ)^(16*a-4) := by
  have hc := zero_lt_one.trans_le h.one
  have h₀ := b_pos h.toParameters.lo
  refine ⟨h.probe.trans (pow_le_pow_right₀ h.one (by decide)),?_⟩
  have ht : 2*(k:ℝ)/c^1002 ≤ 1/c := by
    rw [div_le_div_iff₀ (by positivity) hc,one_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right h.probe hc.le
  apply (pow_le_pow_left₀ (by positivity) ht k).trans
  rw [div_pow,one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    ((pow_le_pow_right₀ (b_one h.toParameters.lo) (Nat.le_succ _)).trans (reserve h ha))

theorem tail (ha : a ≤ 470) (hd : d+d+1 ≤ B) :
    ((d+d:ℕ):ℝ)+1 ≤ (1/(B:ℝ)^(16*a-4))^2 * (c^(2*k+1))^2 := by
  have h₀ := b_pos h.toParameters.lo
  have ht := (reserve h ha).trans (pow_le_pow_right₀ h.one (show k ≤ 2*k+1 by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _))
  apply le_trans (by exact_mod_cast hd : ((d+d:ℕ):ℝ)+1 ≤ B)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ (b_one h.toParameters.lo) (by omega)

theorem price (ha₀ : 1 ≤ a) (hd : d+d+1 ≤ B) :
    (2:ℝ)^(128*(2*k)) * ((d:ℝ)+1) * (1/(B:ℝ)^(4*a-1))^7 ≤
      (1/((B:ℝ)^(7*a-3))^2)^2 := by
  have h₀ := b_pos h.toParameters.lo
  have hd' : (d:ℝ)+1 ≤ B := by exact_mod_cast (show d+1 ≤ B by omega)
  rw [show 128*(2*k) = 256*k by omega]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul h.price hd' (by positivity) (by positivity)) (by positivity)).trans
  rw [← sq,div_pow,div_pow,one_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_mul,← pow_mul,← pow_add,← pow_mul]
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
    exact (pow_le_pow_right₀ (by norm_num) (by omega : 2*(2*k) ≤ 256*k)).trans h.price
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

theorem unscale {x : ℝ} (hma : 16*a ≤ m+3) (hx : x ≤ 1/((B:ℝ)^(7*a-3))^2) :
    ((B:ℝ)^m)^2*x ≤ ((B:ℝ)^(m-(7*a-3)))^2 := by
  have hp := b_pos h.toParameters.lo
  have hle : 7*a-3 ≤ m := by omega
  have he : (B:ℝ)^m = (B:ℝ)^(m-(7*a-3)) * (B:ℝ)^(7*a-3) := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [he,mul_pow,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end LogRank.Slope.Fit
