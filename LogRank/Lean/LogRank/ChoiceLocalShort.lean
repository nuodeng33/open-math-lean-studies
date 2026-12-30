module

public import LogRank.ChoiceLocalList

/-! On each dense address fiber the list of exceptional opposite addresses is shorter than half the retained list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

open JointAddress (large)
variable [Fintype I] {R : Finset (SlotMix.Domain n)} {P : Matrix ↥R I ℝ}
  {x : Fin (slots n)} {U : Finset (Fin (slots n))}

theorem short (hn : 16 ≤ n) (hk : 2^12*k ≤ letters n)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hr : P.rank ≤ 2^k) (hx : x ∈ large R 5)
    (hu : Fintype.card (Fin (slots n)) ≤ 2^5*U.card) :
    2*(exceptions P (2^n) x).card < U.card := by
  have hM : 32768 ≤ (2:ℝ)^n := (show 32768 ≤ (2:ℝ)^16 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) hn)
  have hb := small_list (log_ok hn) hM hp hr hx
  let b := (exceptions P (2^n) x).card
  have he : b*n ≤ 2^23*(1+k) := by
    have hh := mul_le_mul_of_nonneg_left (SlotMix.log_scale n) (Nat.cast_nonneg (α := ℝ) b)
    have ht : (b:ℝ)*n ≤ 2^23*(1+(k:ℝ)) := by
      change (b:ℝ)*_ ≤ _ at hb
      linarith only [hh,hb]
    exact_mod_cast ht
  have hh : 2^12 ≤ letters n :=
    Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ 4*n)
  have ht := slot_floor (by omega : 0 < n)
  rw [Fintype.card_fin] at hu
  have hv := Nat.mul_le_mul_right n hu
  rw [Nat.mul_assoc] at hv
  have h₀ : 2*b*n < U.card*n := by rw [Nat.mul_assoc]; omega
  exact Nat.lt_of_mul_lt_mul_right h₀

end LogRank.ChoiceLocal
