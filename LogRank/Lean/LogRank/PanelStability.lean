module

public import LogRank.PanelTrade

/-! A low-rank change of colour preserves the logarithmic scale of the real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture
variable {p : ℕ} {g : Indexed n (2^m) → Indexed n (2^m) → Bool}

theorem noisy_rank (B : Board n) (hn : n = 64*m) (hp : 0 < p) (hm : 2097152*p ≤ m)
    (hg : (bitMatrix g).rank ≤ 2^p) :
    2^(m-1) ≤ (commMatrix (noisy B g)).rank ∧
      (commMatrix (noisy B g)).rank ≤ 2^(131331*m) := by
  rw [matrix_eq]
  constructor
  · have h := noisy_rank_lower B (by omega) g
    have h₁ := hg.trans (Nat.pow_le_pow_right (by decide) (show p ≤ m-1 by omega))
    have ha : 2^m = 2^(m-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hi := mark_rank B (2^m)
  have bound (i : ℕ) : 2^i + 1 ≤ (2:ℕ)^(i+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos i
    omega
  have he : (bitMatrix (mark B (2^m))).rank + 1 ≤ 2^(2052*n+1+1+(m+1)) := by
    apply hi.trans
    rw [pow_add _ (2052*n+1+1),pow_succ' _ (2052*n+1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (bound _)) (bound _)
  have hv := change_cap (f := mark B (2^m)) le_rfl hg
  apply (Nat.le_succ _).trans (hv.trans _)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) (bound p)).trans
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem noisy_cover (B : Board n) (hn : n = 64*m) (hp : 0 < p) (hm : 2097152*p ≤ m)
    (hg : (bitMatrix g).rank ≤ 2^p) (b : Bool) {d : ℕ} (hc : Covers (noisy B g) b d) :
    2^(m*m/2) ≤ d :=
  many_panels B hn hp hm hg b
    ((show b.toNat ≤ 1 by cases b <;> decide).trans (Nat.one_le_pow _ _ (by decide)))
    (Panels.of_cover hc)

theorem noisy_depth (B : Board n) (hn : n = 64*m) (hp : 0 < p) (hm : 2097152*p ≤ m)
    (hg : (bitMatrix g).rank ≤ 2^p) :
    m*m/2 ≤ detCommComplexity (noisy B g) ∧
      detCommComplexity (noisy B g) ≤ 8192*m*m+m+1 := by
  constructor
  · apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    exact noisy_cover B hn hp hm hg false ((computes_min _).covers _)
  apply Computes.cost_le
  apply computes_direct
  rw [show 8192*m*m = 2*n*n by rw [hn]; ring,pow_add,pow_mul _ (2*n),pow_mul _ 2]
  simp [Indexed,Square,Letter]

end LogRank.BlockLift
