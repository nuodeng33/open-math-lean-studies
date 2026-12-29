module

public import LogRank.AbundantProcess

/-! Explicit costs for repeated splitting and protection against erasures. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

theorem decay (ht : 0 < t) : 2*(t-1)^t ≤ t^t := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₁ : (2:ℝ) ≤ (1+1/t)^t := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [one_div_pos.mpr hp] : (-2:ℝ) ≤ 1/t) t)
    rw [mul_one_div_cancel hp.ne']
    norm_num
  have h₂ : ((1+1/(t:ℝ))*(t-1))^t ≤ (t:ℝ)^t := by
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith))
    field_simp
    linarith
  rw [mul_pow] at h₂
  have hx := (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (sub_nonneg.mpr hn) _)).trans h₂
  have he : (↑(t-1:ℕ):ℝ) = t-1 := by rw [Nat.cast_sub ht];simp
  rw [← he] at hx
  exact_mod_cast hx

theorem survival (ht : 0 < t) : (32*t)^(8*t) ≤ 2*(32*t-1)^(8*t) := by
  let a := 32*t
  have hp : (0:ℝ) < a := by unfold a;positivity
  have hz : 1 ≤ a := by unfold a;omega
  have hl : ((1/2:ℝ)) ≤ (1 + -(1/a))^(8*t) := by
    apply le_trans _ (one_add_mul_le_pow (by
      have h : (1:ℝ) ≤ a := by exact_mod_cast hz
      have hh : (1:ℝ)/a ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      linarith : (-2:ℝ) ≤ -(1/a)) (8*t))
    push_cast
    field_simp
    unfold a
    push_cast
    nlinarith
  have he : (↑(a-1:ℕ):ℝ) = (1 + -(1/a)) * a := by
    rw [Nat.cast_sub hz,Nat.cast_one]
    field_simp
    ring
  change a^(8*t) ≤ 2*(a-1)^(8*t)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,he,mul_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hl (show (0:ℝ)≤(a:ℝ)^(8*t) by positivity)]

end LogRank.Abundant
