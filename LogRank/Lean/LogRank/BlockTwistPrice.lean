module

public import LogRank.BlockTwistBase

/-! A uniform lower bound for product rectangles controls the even grid
on arbitrary repeated row and column lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset Grid ParityGrid Real
variable {X Y I J : Type} {f : X → Y → Bool} {k h t : ℕ}

private theorem uniform_sum (A : Type) [Fintype A] [Nonempty A] :
    ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

theorem Large.price [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hf : Large f k) (hk : k+1 ≤ 2^h) (a : I → X) (b : J → Y) (ht : Even t) :
    1 ≤ (2:ℝ)^((2*h)*t) * moment (fun x y => f (a x) (b y)) t := by
  obtain ⟨U,V,c,hu,hc⟩ := hf I J a b
    (fun _ => (Fintype.card I : ℝ)⁻¹) (fun _ => (Fintype.card J : ℝ)⁻¹)
    (fun _ => by positivity) (uniform_sum I) (fun _ => by positivity) (uniform_sum J)
  have hh : ((k:ℝ)+1)^2 ≤ 2^(2*h) := by
    rw [Nat.mul_comm 2 h, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _
  have he : 1/(2:ℝ)^(2*h) ≤ frac U * frac V := by
    apply (div_le_div_of_nonneg_left zero_le_one (by positivity) hh).trans
    simpa only [frac,sum_const,nsmul_eq_mul,div_eq_mul_inv] using hu
  rw [div_le_iff₀ (by positivity), mul_comm] at he
  have hi := pow_le_pow_left₀ (by norm_num) he t
  rw [one_pow,mul_pow,← pow_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (block_le hc ht) (by positivity))

theorem Large.light (hf : Large f k) (hk : k+1 ≤ 2^h) : Light f (2*h) := by
  intro A B _ _ _ _ a b t ht hp
  have hm := moment_pos (fun x y => f (a x) (b y)) ht
  have hs := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) zero_lt_one
    (hf.price hk a b ht)
  rw [logb_one,logb_mul (by positivity) hm.ne',logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at hs
  rw [debit,div_le_iff₀ (by positivity)]
  push_cast at hs ⊢
  linarith only [hs]

end LogRank.BlockLift
