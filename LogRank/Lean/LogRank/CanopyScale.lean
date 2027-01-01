module

public import LogRank.CanopyLarge

/-! All cut, rank, and protocol budgets at a common scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

def target (d r : ℕ) := exp (103*factorCost d * √(log ((r:ℝ)+1)))

theorem choose_base (hd : 1000000 ≤ d) (hr : target d r < (r:ℝ)+1) :
    ∃ e g K q : ℕ, 2^256 ≤ K ∧ e^8 ≤ K ∧ Pulse.Budget d e g K ∧
      ((K:ℝ)^204009 ≤ target d r) ∧ r+1 ≤ K^q ∧ 2403*q ≤ e ∧
      0 < q ∧ (q:ℝ) ≤ 4002 * √(log ((r:ℝ)+1)) := by
  let N := exp (factorCost d * √(log ((r:ℝ)+1)))
  obtain ⟨h₀,ht,hn,hr',hs⟩ := large_log hd hr
  obtain ⟨e,g,K,hb,hk,he,hrk,hl,hu⟩ := PaneScale.scale hd ht (small_log h₀ hs)
  have hk' : 1 < K := by omega
  have h1 : 2 ≤ (K:ℝ) := by exact_mod_cast hk'
  have h2 : 1 ≤ (K:ℝ) := le_trans (by norm_num) h1
  have hm : K ≤ r+1 := by
    exact_mod_cast ((le_self_pow₀ h2 (by decide : (2000:ℕ) ≠ 0)).trans (hl.trans hn))
  obtain ⟨q,hq1,hq,hb',hlog⟩ := order_from_power hk' hm hrk
  refine ⟨e,g,K,q,hk,he,hb,?_,hq,hb',hq1,
    length_bound h1 (exp_pos _ : 0 < N) hu hr' hlog⟩
  have h := pow_le_pow_left₀ (by positivity) hl 103
  rw [← pow_mul,← Real.exp_natCast_mul,Nat.cast_ofNat,← mul_assoc] at h
  exact (pow_le_pow_right₀ h2 (by decide : 204009 ≤ 2000 * 103)).trans h

end LogRank.Canopy
