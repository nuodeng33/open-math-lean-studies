module

public import LogRank.PanelResistance

/-! Express the protection thresholds entirely in terms of the ranks of the actual tables. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture
variable {r p k d : ℕ} {X : Type}

def loss : ℕ := 131331*2097152

theorem small_rank (hm : m = 2097152*p) (hr : r ≤ 2^(131331*m)) (hk : k^loss ≤ r) :
    k ≤ 2^p := by
  have he : (2^p)^loss = (2:ℕ)^(131331*m) := by
    rw [← pow_mul,hm]
    unfold loss
    congr 1
    ring
  by_contra! hg
  have hh := pow_lt_pow_left₀ hg (Nat.zero_le _) (by unfold loss; decide : loss ≠ 0)
  rw [he] at hh
  exact (hk.trans hr).not_gt hh

theorem normalized_cost (hm : 16 ≤ m) (hr : r ≤ 2^(131331*m)) :
    height r ^ 2 ≤ m*m/2 * loss := by
  have hl : height r ≤ 131332*m := by
    apply (height_mono hr).trans
    rw [height,Nat.log_pow (by decide : 1 < 2)]
    omega
  apply (Nat.pow_le_pow_left hl 2).trans
  rw [mul_pow,sq m]
  have := Nat.le_mul_of_pos_right m (show 0 < m by omega)
  unfold loss
  omega

theorem normalized_panels (hm : 16 ≤ m) (hr : r ≤ 2^(131331*m)) (hd : 2^(m*m/2) ≤ d) :
    2^(height r ^ 2) ≤ d^loss := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (normalized_cost hm hr)).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left hd _

theorem Resistant.height_floor {f : X → X → Bool} (h : Resistant m p f) :
    m ≤ height (commMatrix f).rank := by
  apply le_trans _ (height_mono h.rank.1)
  rw [height,Nat.log_pow (by decide : 1 < 2)]
  omega

theorem Resistant.depth_range {f : X → X → Bool} (h : Resistant m p f) (hm : 16 ≤ m) :
    height (commMatrix f).rank ^ 2 ≤ detCommComplexity f * loss ∧
    detCommComplexity f ≤ 8194 * height (commMatrix f).rank ^ 2 := by
  refine ⟨(normalized_cost hm h.rank.2).trans (Nat.mul_le_mul_right loss h.depth.1),
    h.depth.2.trans ?_⟩
  apply le_trans _ (Nat.mul_le_mul_left 8194 (Nat.pow_le_pow_left h.height_floor 2))
  rw [sq,← Nat.mul_assoc]
  have := Nat.le_mul_of_pos_right m (show 0 < m by omega)
  rw [Nat.mul_assoc 8192,Nat.mul_assoc 8194]
  omega

end LogRank.BlockLift
