module

public import LogRank.EvasiveStep

/-! The original real-exponent conjecture is equivalent to saving one bit over the trivial length plus answer at a single length per rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem one_of_claim (hc : Claim) : OneBit := by
  obtain ⟨A,p,h⟩ := claim_iff_polyCost.mp hc
  refine ⟨A+1,p+1,fun r hr => ?_⟩
  have hp := height_pos r
  have hh : height r ≤ height r^(p+1) := by
    simpa using Nat.pow_le_pow_right hp (Nat.le_add_left 1 p)
  have ht : A*height r^p ≤ (A+1)*height r^(p+1) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hp (Nat.le_succ _))
  refine ⟨_,le_rfl,(lt_two_height r).le.trans
    (Nat.pow_le_pow_right (by decide) (hh.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos A)))),?_⟩
  intro f hf
  have he := (h _ _ f).cost_le
  rw [matrix_eq] at hf
  rw [hf] at he
  exact he.trans ht

theorem price_bound {A p H : ℕ} (hh : 1 ≤ H) :
    8*H*(fee 8 (A*H^p)+H)+2 ≤ (80*A+90)*H^(p+2) := by
  have h₁ : H^(p+1) ≤ H^(p+2) := Nat.pow_le_pow_right hh (by omega)
  have h₂ : H^2 ≤ H^(p+2) := Nat.pow_le_pow_right hh (by omega)
  have h₃ : H ≤ H^(p+2) := by simpa using Nat.pow_le_pow_right hh (Nat.le_add_left 1 (p+1))
  have h₄ : 1 ≤ H^(p+2) := one_le_pow₀ hh
  unfold fee
  rw [show 8*H*((A*H^p+1)*(8+2)+H)+2 =
    80*A*H^(p+1)+80*H+8*H^2+2 by ring,add_mul (80*A)]
  have h₅ := Nat.mul_le_mul_left (80*A) h₁
  omega

theorem claim_of_one (hc : OneBit) : Claim := by
  obtain ⟨A,p,h⟩ := hc
  apply claim_iff_polyCost.mpr
  refine ⟨80*A+90,p+2,fun X Y _ _ f => ?_⟩
  let R := (bitMatrix f).rank
  have hs : ∀ t ≤ R, 2 ≤ t → ∃ n ≤ A*height R^p, t ≤ 2^n ∧ Saves t n := by
    intro t ht hi
    obtain ⟨n,hn,hm,he⟩ := h t hi
    exact ⟨n,hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono ht) p)),hm,he⟩
  exact (scale hs X Y f le_rfl).weaken (price_bound (height_pos R))

theorem claim_iff_one_bit : Claim ↔ OneBit := ⟨one_of_claim,claim_of_one⟩

end LogRank.Evasive
