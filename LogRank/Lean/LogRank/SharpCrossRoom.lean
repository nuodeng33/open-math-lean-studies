module

public import LogRank.SharpCrossStage

/-! Sufficient room for the dyadic descent at a prescribed intrinsic rank.
No integrality condition on the sixty-fourth root of n is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {n r e : ℕ}

private theorem root (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ x = t^(2^m) := by
  induction m with
  | zero => exact ⟨x,hx,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht,he⟩ := ih
    exact ⟨√t,sqrt_nonneg _,by rw [pow_succ' 2 m,pow_mul,sq_sqrt ht,← he]⟩

theorem positive (hn : 2^(8192*(e+3)) ≤ n) : 0 < n :=
  lt_of_lt_of_le (by positivity) hn

private theorem size {k : ℕ} (hk : 0 < k) (hm : 2*k ≤ n) : 5*k+3 ≤ 16*n^2 := by
  have hs : n ≤ n^2 := Nat.le_self_pow (by decide) _
  omega

theorem room (hr : r ≤ n^e) (hn : 2^(8192*(e+3)) ≤ n) :
    ∃ t : ℝ, 16 ≤ t ∧ (n:ℝ) = t^64 ∧ ∃ k : ℕ, 0 < k ∧ 5*k+3 ≤ 16*n^2 ∧
      rankPrice r n ^ 256 ≤ t^(9*k) ∧ (2:ℝ)^k ≤ t^32 := by
  obtain ⟨t,ht,he⟩ := root (n:ℝ) (by positivity) 6
  change (n:ℝ) = t^64 at he
  have ht' : 16 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : 64 ≠ 0) ht
    rw [← he]
    have hh : (16:ℕ)^64 ≤ n := by
      rw [show (16:ℕ)=2^4 by decide,← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hn
    exact_mod_cast hh
  let k := 4096*(e+3)
  have hk : 0 < k := by unfold k; omega
  have h₂ : 2^(2*k) ≤ n := by rw [show 2*k = 8192*(e+3) by unfold k;omega];exact hn
  have hm : 2*k ≤ n := Nat.lt_two_pow_self.le.trans h₂
  refine ⟨t,ht',he,k,hk,size hk hm,?_,?_⟩
  · have h₁ : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hb : (r:ℝ)^2 ≤ ((n:ℝ)^e)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
    have ha : rankPrice r n ≤ (n:ℝ)^(2*e+5) := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ hb (by positivity) (by positivity)) (by positivity : 0 ≤ (n:ℝ)^4)).trans_eq ?_
      rw [← pow_mul,← pow_succ',← pow_add,show e*2+1+4 = 2*e+5 by omega]
    apply (pow_le_pow_left₀ (by unfold rankPrice; positivity) ha 256).trans
    rw [he,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by linarith only [ht']) (by unfold k;omega)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul,show (32:ℕ)*2=64 by decide,← he,Nat.mul_comm k 2]
  exact_mod_cast h₂

theorem range_bound {t : ℝ} {j k : ℕ} (he : (n:ℝ) = t^64) (hu : (2:ℝ)^k ≤ t^32)
    (hj : j < k) : ((n^2 * 2^j : ℕ):ℝ) ≤ t^160 := by
  push_cast
  apply (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj.le).trans hu) (by positivity)).trans_eq
  rw [he,← pow_mul,← pow_add]

end LogRank.Jet.SharpCross
