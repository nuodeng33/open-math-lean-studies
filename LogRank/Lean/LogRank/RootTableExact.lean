module

public import LogRank.RootTableReverse

/-! Uniform exclusion of persistent two-sided obstructions is equivalent to the original real-rank conjecture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}


theorem threshold_le (hh : height r ≤ k) : threshold r k ≤ 16777237*k^7 := by
  have hk := (height_pos r).trans_le hh
  have hv : k ≤ k^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hk (by decide : 1 ≤ 6)
  have h₁ : height r+1 ≤ 2*k := by omega
  have h₂ : k + (8*(256*(16*k^2)^3)+3)+4+height r ≤ 8388617*k^6 := by
    nlinarith only [hh,hk,hv]
  unfold threshold Cascade.price
  rw [pow_zero,Nat.sub_self,mul_zero,add_zero]
  have hw : 0 < k^7 := by positivity
  nlinarith only [Nat.mul_le_mul h₁ h₂,hw]

def NoPersistence : Prop :=
  ∃ A p : ℕ, 3072 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      ∀ S T, ¬ Persistent f S T (A*height r^p)

theorem of_claim (h : Claim) : NoPersistence := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+3072,p+1,by omega,by omega,fun r X Y _ _ f hr _ _ => ?_⟩
  apply of_short ((show 3072 ≤ A+3072 by omega).trans
    (Nat.le_mul_of_pos_right _ (by have := height_pos r; positivity))) (hp _ _ f)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left (height_mono hr) p).trans
      (Nat.pow_le_pow_right (height_pos r) (Nat.le_succ _))))
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)

theorem claim_of (h : NoPersistence) : Claim := by
  obtain ⟨A,p,hA,hp,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨16777237*A^7,p*7,fun X Y _ _ f => ?_⟩
  let r := (commMatrix f).rank
  have hh : height r ≤ A*height r^p := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < A))
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  have ht : detCommComplexity f ≤ threshold r (A*height r^p) := by
    by_contra! hn
    obtain ⟨L,J,_,_,l,e,S,T,hg⟩ := persistent (f := f) le_rfl hh hn
    exact he r L J _ (rank_pullInputs f l e) S T hg
  apply (computes_iff _).mpr
  refine (ht.trans (threshold_le hh)).trans_eq ?_
  change _ = _ * height r ^ (p*7)
  rw [pow_mul,mul_pow,mul_assoc]

theorem claim_iff : Claim ↔ NoPersistence := ⟨of_claim,claim_of⟩

end LogRank.RootTable
