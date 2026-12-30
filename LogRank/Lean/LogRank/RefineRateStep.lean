module

public import LogRank.RefineBase

/-! Pick the first admissible rank cap above the input rank. Its predecessor
gives a lower bound on the scale of the logarithmic estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Real
open scoped Classical

namespace Rate
variable {q n r N : ℕ}

/-- The fixed multiplier q will enforce both lower bounds on the base. -/
def cap (q n : ℕ) := ((q*n)^n)^(2878*n)

theorem bracket (hq : 1 ≤ q) (hN : 1 ≤ N) (hr : cap q N ≤ r) :
    ∃ n : ℕ, N ≤ n ∧ n^(n*(2878*n)) ≤ r ∧ r+1 ≤ cap q (n+1) := by
  have ex : ∃ t : ℕ, r+1 ≤ cap q (N+t) := by
    refine ⟨r,?_⟩
    have ha : r+1 ≤ q*(N+r) := (show r+1 ≤ N+r by omega).trans
      (Nat.le_mul_of_pos_left _ hq)
    exact (ha.trans (Nat.le_self_pow (by omega : N+r ≠ 0) _)).trans
      (Nat.le_self_pow (by omega : 2878*(N+r) ≠ 0) _)
  have hu := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro he
    rw [he, Nat.add_zero] at hu
    exact (Nat.not_succ_le_self _) (hu.trans hr)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨N+t,Nat.le_add_right _ _,?_,by rwa [ht] at hu⟩
  have hl : cap q (N+t) ≤ r := le_of_not_gt (Nat.find_min ex (m:=t) (by omega))
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hq) _) _).trans hl

theorem lower (hn : 1 ≤ n) (hl : 1 ≤ log (n:ℝ)) (hr : n^(n*(2878*n)) ≤ r) :
    √5756 * ((n:ℝ)*log n) ≤
      √((2+log ((r:ℝ)+1))*log (2+log ((r:ℝ)+1))) := by
  let J := 2+log ((r:ℝ)+1)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hs : (n:ℝ)^(n*(2878*n)) ≤ (r:ℝ)+1 :=
    (show (n:ℝ)^(n*(2878*n)) ≤ r by exact_mod_cast hr).trans
      (le_add_of_nonneg_right zero_le_one)
  have ht := log_le_log (by positivity) hs
  rw [log_pow] at ht
  push_cast at ht
  have hj : 2878*(n:ℝ)^2*log n ≤ J := by unfold J; linarith only [ht]
  have h₁ : (n:ℝ)^2 ≤ J := by
    linarith only [hj,mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  have h₂ := log_le_log (by positivity : 0 < (n:ℝ)^2) h₁
  rw [log_pow,Nat.cast_ofNat] at h₂
  have h₃ : 0 < J := lt_of_lt_of_le (by positivity) h₁
  have h₄ : 0 ≤ log J := by linarith only [h₂,hl]
  change _ ≤ √(J*log J)
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5756),sq_sqrt (mul_nonneg h₃.le h₄)]
  exact (show 5756*((n:ℝ)*log n)^2 = (2878*(n:ℝ)^2*log n)*(2*log n) by ring).trans_le
    (mul_le_mul hj h₂ (by linarith only [hl]) h₃.le)

end Rate
end LogRank.Refine
