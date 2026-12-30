module

public import LogRank.RefineAllCompare

/-! Convert the two neighboring logarithmic estimates to a bound on
the actual cost plus one, uniformly in the rank cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
variable {q n : ℕ} {J : ℝ}

private theorem price {a b t : ℝ} (hj : 129000000 ≤ J)
    (ht : 26 ≤ t) (hb : 0 ≤ b) (hr : 2878*t^2*a ≤ J)
    (hc : 458*b^2 ≤ 1632*(a*log J)) :
    72001*(t+1)*b ≤ 2633*√(J*log J) := by
  have hl : 0 ≤ log J := log_nonneg (by linarith only [hj])
  have hp : 0 ≤ J*log J := mul_nonneg (by linarith only [hj]) hl
  have hs : 72001*(t+1)*b ≤ (72001*27/26)*t*b :=
    mul_le_mul_of_nonneg_right (by linarith only [ht]) hb
  apply hs.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (2633:ℝ),sq_sqrt hp]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t),
    mul_le_mul_of_nonneg_right hr hl,hp]

private theorem add_unit {x : ℝ} (hx : 1 ≤ x) :
    log (x+1) ≤ log 2+log x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [← log_mul (by norm_num) hp.ne']
  exact log_le_log (by positivity) (by linarith only [hx])

set_option exponentiation.threshold 74000 in
theorem bound (hq : log (q:ℝ) = 96*log 2) (hp : 0 < q) (hn : 26 ≤ n)
    (hj : 129000000 ≤ J) (hr : 2878*(n:ℝ)^2*log (base q n:ℝ) ≤ J) :
    (((base q (n+1))^(n+1):ℕ):ℝ)^72000+1 ≤ exp (2633*√(J*log J)) := by
  have h₁ := base_log hq hp (n+1)
  have h₂ : 0 ≤ log (base q (n+1):ℝ) := by linarith only [h₁,log_two_gt_d9]
  have h₃ : 1 ≤ (base q (n+1):ℝ) := by
    exact_mod_cast (hp.trans_le (show q ≤ base q (n+1) from le_max_left _ _) :
       0 < base q (n+1))
  rw [Nat.cast_pow]
  apply (log_le_iff_le_exp (by positivity)).mp
  apply (add_unit (one_le_pow₀ (one_le_pow₀ h₃))).trans
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  apply le_trans _ (price hj (by exact_mod_cast hn : (26:ℝ) ≤ n) h₂ hr
    (compare hq hp hn hj hr))
  linarith only [h₁,log_two_gt_d9,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h₂]

end LogRank.Refine.All
