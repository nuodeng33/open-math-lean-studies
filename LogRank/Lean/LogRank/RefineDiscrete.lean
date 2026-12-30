module

public import LogRank.RefineBlocks

/-! The two speaker counts give a bound on the unrestricted deterministic cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 74000

private theorem charge (h : Parameters k s B) (hr : r+1 ≤ B^(2878*k)) :
    height r*((B^71800+2)+height r)+2+
    (height r*((B^17493+4)+height r)+1) ≤ B^72000 := by
  have hb := h.small
  have he : 0 < B := by omega
  have hx : height r ≤ 2*B^3 := by
    have ht := height_mono ((Nat.le_add_right r 1).trans (h.width hr))
    change height r ≤ Nat.log 2 (2^(B^3))+1 at ht
    rw [Nat.log_pow (by decide)] at ht
    have h₀ : 0 < B^3 := by positivity
    omega
  have hh : 2*B^3 ≤ B^71800 := (Nat.mul_le_mul_right _ h.lo).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right he (by decide))
  have hl : B^17493 ≤ B^71800 := Nat.pow_le_pow_right he (by decide)
  have hs : 4 ≤ B^71800 := le_trans (by omega : 4 ≤ B) (Nat.le_self_pow (by decide) _)
  have hr' := Nat.mul_le_mul hx
    (show (B^71800+2+height r)+(B^17493+4+height r) ≤ 6*B^71800 by omega)
  rw [mul_add,show 2*B^3*(6*B^71800) = 12*B^71803 by
    rw [mul_mul_mul_comm,← pow_add]; simp only [Nat.reduceAdd,Nat.reduceMul]] at hr'
  have hp : 32*B^71803 ≤ B^72000 := (Nat.mul_le_mul_right (B^71803) hb).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right he (by decide : 71803+1 ≤ 72000))
  have hl' : 0 < B^71803 := by positivity
  omega

theorem discrete [Fintype X] [Fintype Y] (h : Parameters k s B)
    (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(2878*k)) :
    detCommComplexity f ≤ B^72000 := by
  obtain ⟨P,he,h₁,h₂,hd⟩ := Asym.Blocks.protocol (blocks h hr) hf
  apply Computes.cost_le
  exact ⟨P,he,hd.trans ((Nat.add_le_add h₁ h₂).trans (charge h hr))⟩

end LogRank.Refine
