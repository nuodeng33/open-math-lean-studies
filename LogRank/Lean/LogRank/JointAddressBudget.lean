module

public import LogRank.JointAddressScale

/-! The two short lists, the two translation indices and the perturbation margin fit simultaneously. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

theorem allowed (hn : 8 ≤ n) (hh : 1 ≤ h) (hk : h ≤ n)
    (hc : k ≤ 2^(4*n)) :
    2^18*(k+(loss n h+1)+height (2^(66*n)*(132*n)+1)+1) ≤ 2^(8*n) := by
  have hl := loss_upper (by omega : 1 ≤ n) hh hk
  have hs := bits (66*n) (132*n)
  have he := room hn
  have hr : 2^(2*n) ≤ (2:ℕ)^(4*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj : k+(loss n h+1)+height (2^(66*n)*(132*n)+1)+1 ≤ 2^(4*n+2) := by
    rw [pow_succ] at hl
    rw [pow_add]
    norm_num
    omega
  apply (Nat.mul_le_mul_left _ hj).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_bits (n : ℕ) :
    Real.sqrt (Fintype.card (Paths.Bits (132*n)):ℝ) = 2^(66*n) := by
  have h : Fintype.card (Paths.Bits (132*n)) = 2^(132*n) := by
    simp [Paths.Bits,Paths.Word]
  rw [h,Nat.cast_pow,Nat.cast_ofNat,show 132*n = 66*n*2 by omega,
    pow_mul,Real.sqrt_sq (by positivity)]

theorem price_gap (hn : 1 ≤ n) (hk : k ≤ 2^(4*n)) :
    (k:ℝ) < 2^(66*n)*(3/4-(1:ℝ)/2) := by
  have hi : (2:ℝ)^(4*n+3) ≤ 2^(66*n) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at hi
  have hp : (0:ℝ) < 2^(4*n) := by positivity
  linarith only [hi,hp,show (k:ℝ) ≤ 2^(4*n) from by exact_mod_cast hk]

end LogRank.JointAddress
