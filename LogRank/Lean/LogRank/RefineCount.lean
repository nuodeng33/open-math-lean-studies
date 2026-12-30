module

public import LogRank.RefineRoom

/-! Dimension and number of tests after forty-five times the split length in steps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

namespace Parameters
variable (h : Parameters k s B)
include h

theorem length : lastLength (45*k) k + lastLength (45*k) k + 1 ≤ B := by
  rw [length_eq]
  have hx : 4^(45*k)*k ≤ 2^(91*k) := by
    rw [show 91*k=2*(45*k)+k by omega,pow_add,pow_mul 2 2]
    exact Nat.mul_le_mul_left (4^(45*k)) Nat.lt_two_pow_self.le
  have hp : 2^(91*k+2) ≤ B :=
    (Nat.pow_le_pow_right (by decide) (by have := h.pos;omega)).trans h.seed
  rw [pow_add] at hp
  have hm : 1 ≤ 2^(91*k) := Nat.one_le_pow _ _ (by decide)
  omega

theorem count : 2*k*(45*k) ≤ B := by
  have hh : 2*k*(45*k) ≤ (2^1*2^k)*(2^6*2^k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
  rw [← pow_add,← pow_add,← pow_add] at hh
  exact hh.trans ((Nat.pow_le_pow_right (by decide) (by have := h.pos;omega)).trans h.seed)

theorem letters :
    (170*k+1 + stepCost (170*k)*(2*k*(45*k))) * ((8*k)^(45*k)*k) ≤ B^50 := by
  have ha := h.scale
  have hb := h.param
  have hk := h.pos
  have hx := h.lo
  have hl : stepCost (170*k) ≤ B := by unfold stepCost;omega
  have h₁ : 170*k+1 + stepCost (170*k)*(2*k*(45*k)) ≤ B^4 := by
    have h₂ := Nat.mul_le_mul hl h.count
    have h₃ : B ≤ B*B := Nat.le_mul_of_pos_left _ (by omega)
    apply le_trans (b:=2*(B*B)) (by omega)
    apply (Nat.mul_le_mul_right _ hx).trans
    rw [← sq,← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hw : (8*k)^(45*k) ≤ B^45 := by
    rw [h.power,← pow_mul,Nat.mul_comm k 45]
    exact Nat.pow_le_pow_left (by omega) _
  have he := Nat.mul_le_mul h₁ (Nat.mul_le_mul hw (show k ≤ B by omega))
  rwa [← pow_succ,← pow_add] at he

end Parameters

end LogRank.Refine
