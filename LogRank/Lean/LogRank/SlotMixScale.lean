module

public import LogRank.SlotMixLower
public import LogRank.SlotLetters

/-! An address length that realizes the information threshold at every integer scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

def letters (n : ℕ) := 2^(4*n)
def slots (n : ℕ) := 2^20 * (letters n / n + 1)

theorem slots_pos (n : ℕ) : 0 < slots n := by unfold slots; positivity

theorem log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem log_scale (n : ℕ) : (n:ℝ)/2 ≤ Real.log ((2:ℝ)^n) := by
  rw [Real.log_pow,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left log_two (by positivity)

theorem slot_floor (hn : 0 < n) : 2^20 * (1+letters n) ≤ slots n * n := by
  unfold slots
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h := Nat.div_add_mod (letters n) n
  have h' := Nat.mod_lt (letters n) hn
  rw [add_mul,one_mul,mul_comm _ n]
  omega

theorem scale_le (hn : 16 ≤ n) :
    (2:ℝ)^n / √(Fintype.card (SlotBases.T (4*n)):ℝ) ≤ 1/8 := by
  rw [SlotBases.card_T,Nat.cast_pow,Nat.cast_ofNat,show 4*n=n*2*2 by omega,pow_mul,
    Real.sqrt_sq (by positivity),pow_mul]
  have hh : (8:ℝ) ≤ 2^n := by
    exact (show (8:ℝ) ≤ 2^3 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^n)]

end LogRank.SlotMix
