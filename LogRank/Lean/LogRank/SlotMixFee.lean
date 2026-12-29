module

public import LogRank.SlotMixScale

/-! Check the numerical bounds for every allowed integer parameter, including zero mask cost. -/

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

theorem log_ok (hn : 16 ≤ n) : 4 ≤ Real.log ((2:ℝ)^n) :=
  (by have : (16:ℝ) ≤ n := by exact_mod_cast hn
      linarith : (4:ℝ) ≤ n/2).trans (log_scale n)

theorem enough (hn : 16 ≤ n) (hk : k ≤ letters n) :
    2 * fee (slots n) k ((2:ℝ)^n) / slots n ≤ 1/16384 := by
  have hm : 0 < (slots n:ℝ) := Nat.cast_pos.mpr (slots_pos _)
  have hr : (65536:ℝ) ≤ 2^n := (show (65536:ℝ) ≤ 2^16 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) hn)
  have hv : (2:ℝ)^20*(1+k) ≤ slots n*n := by
    exact_mod_cast (Nat.mul_le_mul_left (2^20) (Nat.add_le_add_left hk 1)).trans
      (slot_floor (by omega))
  have hs : (slots n:ℝ)/2^n ≤ slots n / 65536 :=
    div_le_div_of_nonneg_left hm.le (by norm_num) hr
  have hl : 0 < Real.log ((2:ℝ)^n) := lt_of_lt_of_le (by norm_num) (log_ok hn)
  have he : 4*(1+(k:ℝ))/Real.log ((2:ℝ)^n) ≤ slots n/65536 := by
    rw [div_le_iff₀ hl]
    linarith only [hv,mul_le_mul_of_nonneg_left (log_scale n) hm.le,
      show (0:ℝ) ≤ k from Nat.cast_nonneg _]
  rw [fee,div_le_iff₀ hm]
  linarith only [he,hs]

theorem amplitude (n : ℕ) :
    √(Fintype.card (SlotBases.D (4*n)):ℝ) = 2 * (letters n : ℝ) := by
  rw [SlotBases.card_D,Nat.cast_pow,Nat.cast_ofNat,mul_comm 2 (4*n+1),
    pow_mul,Real.sqrt_sq (by positivity),pow_succ,letters,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem below (n : ℕ) (hk : k ≤ letters n) :
    (k:ℝ) < √(Fintype.card (SlotBases.D (4*n)):ℝ) * (3/4) := by
  have hp : 0 < letters n := by unfold letters; positivity
  rw [amplitude]
  have : 0 < (letters n:ℝ) := by exact_mod_cast hp
  linarith only [this,show (k:ℝ) ≤ letters n from by exact_mod_cast hk]

end LogRank.SlotMix
