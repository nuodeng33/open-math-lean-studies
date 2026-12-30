module

public import LogRank.AsymBound
public import LogRank.AsymEvery

/-! A uniform estimate on the worst depth for a growing number of changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Turns

private theorem big (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hw : 1140000*((height n+1)*n) ≤ height r/k+1) : 2*17^k ≤ r := by
  have ht : n ≤ (height n+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  have hx : 8*k ≤ height r := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
  have hz : r ≠ 0 := by
    intro e
    rw [e] at hx
    simp [height] at hx
    omega
  apply le_trans _ (Nat.pow_log_le_self 2 hz)
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 17 ≤ 2^5) k)).trans
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold height at hx; omega)

/-- A single feasible schedule witnesses attainment of both minima. -/
theorem of_list {l : List ℕ} (hL : l.length = k) (hu : Universal l r) :
    Handles k r (cost k r) ∧ cost k r ≤ Turns.price k r+1 := by
  have he : ∃ l : List ℕ, l.length = k ∧ Universal l r ∧ l.sum = Turns.price k r :=
    Nat.sInf_mem (s:={d : ℕ | ∃ l : List ℕ, l.length = k ∧ Universal l r ∧ l.sum = d})
      ⟨_,_,hL,hu,rfl⟩
  have hd : Handles k r (Turns.price k r+1) := by
    obtain ⟨l,hl,hU,hs⟩ := he
    intro X Y _ _ f hr
    obtain ⟨P,hP,hq,hc⟩ := hU.tree hr.le
    exact ⟨P,hP,hq.trans_eq (congrArg (· + 1) hs),hc.trans_eq hl⟩
  exact ⟨Nat.sInf_mem (s:={d | Handles k r d}) ⟨_,hd⟩,
    Nat.sInf_le (s:={d | Handles k r d}) hd⟩

/-- Simultaneous bounds for every admissible k at a given rank. The
lower bound allows widths to be chosen adaptively. The upper bound
comes from a single schedule chosen before the table is known. -/
theorem window (hk : 2 ≤ k)
    (hw : 1140000*((height (root r)+1)*root r) ≤ height r/k+1) :
    ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*cost k r ∧
    cost k r ≤ Turns.price k r+1 ∧
    Turns.price k r + 1 ≤ 2^(height r/k+1600200*root r) := by
  obtain ⟨hh,hle⟩ := of_list (schedule_length hk _) (list hk r)
  obtain ⟨X,_,_,f,_,hf,_,hard⟩ := tree_hard (by omega : 1 ≤ k) (big hk (root_pos r) hw)
  obtain ⟨P,he,hd,hc⟩ := hh X X f hf
  exact ⟨(hard P he hc).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)),
    hle,cost_upper hk (root_pos r) (root_square r) hw⟩

end LogRank.Asym
