module

public import LogRank.RibbonBlocks

/-! An unrestricted binary protocol bound from the real rank alone, with a separate count for the marked columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

private theorem total_cost (h : Parameters k s B) (hr : r+1 ≤ B^(191*k)) :
    height r*((B^4791+1)+height r)+2+
    (height r*((B^2265+1)+height r)+1) ≤ B^4800 := by
  have hb := h.small
  have he : 0 < B := by omega
  have hx : height r ≤ 2*B^3 := by
    have ht := height_mono ((Nat.le_add_right r 1).trans (rank_cap h hr))
    change height r ≤ Nat.log 2 (2^(B^3))+1 at ht
    rw [Nat.log_pow (by decide)] at ht
    have h₀ : 0 < B^3 := by positivity
    omega
  have hh : 2*B^3 ≤ B^4791 := (Nat.mul_le_mul_right _ h.lo).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right he (by decide))
  have hl : B^2265 ≤ B^4791 := Nat.pow_le_pow_right he (by decide)
  have hs : 4 ≤ B^4791 := le_trans (by omega : 4 ≤ B) (Nat.le_self_pow (by decide) _)
  have hr' := Nat.mul_le_mul hx
    (show (B^4791+1+height r)+(B^2265+1+height r) ≤ 6*B^4791 by omega)
  rw [mul_add,show 2*B^3*(6*B^4791) = 12*B^4794 by
    rw [mul_mul_mul_comm,← pow_add]; simp only [Nat.reduceAdd,Nat.reduceMul]] at hr'
  have hp : 32*B^4794 ≤ B^4800 := (Nat.mul_le_mul_right (B^4794) hb).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right he (by decide : 4794+1 ≤ 4800))
  have hl' : 0 < B^4794 := by positivity
  omega

theorem discrete [Fintype X] [Fintype Y] (h : Parameters k s B) (hk : 4 ≤ k)
    (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(191*k)) :
    detCommComplexity f ≤ B^4800 := by
  obtain ⟨P,he,h₁,h₂,hd⟩ := Asym.Blocks.protocol (blocks h hk hr) hf
  apply Computes.cost_le
  exact ⟨P,he,hd.trans ((Nat.add_le_add h₁ h₂).trans (total_cost h hr))⟩

end LogRank.Ribbon
