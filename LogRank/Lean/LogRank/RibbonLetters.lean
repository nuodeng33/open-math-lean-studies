module

public import LogRank.RibbonSchedule

/-! A direct alphabet count and the degree of the terminal Gaussian cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

theorem letters (h : Parameters k s B) :
    (12*k+1 + stepCost (12*k)*(2*k*(3*k))) * ((8*k)^(3*k)*k) ≤ B^8 := by
  have ha := h.scale
  have hb := h.param
  have hk := h.pos
  have hx := h.lo
  have hl : stepCost (12*k) ≤ B := by unfold stepCost;omega
  have h₁ : 12*k+1 + stepCost (12*k)*(2*k*(3*k)) ≤ B^4 := by
    have h₂ := Nat.mul_le_mul hl (calls h)
    have h₃ : B ≤ B*B := Nat.le_mul_of_pos_left _ (by omega)
    apply le_trans (b:=2*(B*B)) (by omega)
    apply (Nat.mul_le_mul_right _ hx).trans
    rw [← sq,← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hw : (8*k)^(3*k) ≤ B^3 := by
    rw [h.power,← pow_mul,Nat.mul_comm k 3]
    exact Nat.pow_le_pow_left (by omega) _
  have he := Nat.mul_le_mul h₁ (Nat.mul_le_mul hw (show k ≤ B by omega))
  rwa [← pow_succ,← pow_add] at he

theorem alphabet (hb : 32 ≤ B) (hc : C ≤ B^8)
    (hd : d ≤ (B^17)^C) : d ≤ 2^(B^10) := by
  have he := Nat.mul_le_mul (by omega : 17 ≤ B) hc
  rw [← pow_succ'] at he
  apply hd.trans
  rw [← pow_mul]
  have h₁ : B ≤ 2^B := Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_left h₁ _).trans
  rw [← pow_mul,show B^10 = B*B^9 by rw [pow_succ']]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ he)

theorem high (h : Parameters k s B) : 2^40 ≤ B := by
  exact ((Nat.pow_le_pow_right (by decide) (by decide : 40 ≤ 96)).trans h.big).trans h.param

theorem rank_cap (h : Parameters k s B) (hr : r+1 ≤ B^(191*k)) :
    r+1 ≤ 2^(B^3) := by
  have he : 191*k ≤ B := le_trans (by have := h.scale;omega) h.param
  exact width_to_cap h.lo he hr

end LogRank.Ribbon
