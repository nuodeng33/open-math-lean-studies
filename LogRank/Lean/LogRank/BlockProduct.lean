module

public import LogRank.BlockProductArea
public import LogRank.ParityDebit

/-! The price of every even grid is bounded by a one-colour cover,
including after arbitrary row and column repetitions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Real ParityGrid
variable {X Y A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {f : X → Y → Bool} {k t h : ℕ} {c : Bool}

theorem product_price (hc : Covers f c k) (a : A → X) (b : B → Y) (ht : Even t) :
    1 ≤ ((k:ℝ)+1)^(2*t) * moment (fun x y => f (a x) (b y)) t := by
  obtain ⟨U,V,d,hu,hd⟩ := uniform_rectangle hc a b
  have hi := pow_le_pow_left₀ (by norm_num) hu t
  rw [one_pow, mul_pow, ← pow_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (block_le hd ht) (by positivity))

theorem cover_debit (hc : Covers f c k) (a : A → X) (b : B → Y) (ht : Even t)
    (hp : 0 < t) :
    debit (fun x y => f (a x) (b y)) t ≤ 2*logb 2 ((k:ℝ)+1) := by
  have hm := moment_pos (fun x y => f (a x) (b y)) ht
  have hs := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) zero_lt_one
    (product_price hc a b ht)
  rw [logb_one, logb_mul (by positivity) hm.ne', logb_pow] at hs
  push_cast at hs
  rw [debit, div_le_iff₀ (by positivity)]
  linarith only [hs]

theorem small_debit (hc : Covers f true (2^h)) (a : A → X) (b : B → Y) (ht : Even t)
    (hp : 0 < t) :
    ParityGrid.debit (fun x y => f (a x) (b y)) t ≤ 2*(h:ℝ)+2 := by
  apply (cover_debit hc a b ht hp).trans
  have hu : (2:ℝ)^h+1 ≤ 2^(h+1) := by
    rw [pow_succ]
    linarith only [show (1:ℝ) ≤ 2^h from one_le_pow₀ (by norm_num)]
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hu
  rw [logb_pow, logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at hl
  push_cast at hl ⊢
  linarith only [hl]

end LogRank.BlockLift
