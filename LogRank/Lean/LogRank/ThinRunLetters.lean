module

public import LogRank.SlopeLetters
public import LogRank.PrecisionRadix
public import LogRank.QuadraticScaleFitBudget
public import LogRank.WeightTollBase

/-! Control the graded alphabet for the full run. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

theorem letters (h : Settings p s B k c) (ht : t ≤ 7989*p) :
    Slope.charge B t * (65536^t*k) ≤ B^5 := by
  have hk : k ≤ B := by
    have : 2*k ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by have := h.many;omega)) h.count
    omega
  have hs : (1000*65536)^t ≤ B := by
    apply (Nat.pow_le_pow_left (by decide : 1000*65536 ≤ 2^26) t).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 26*t ≤ 8192*(34627200*p+3) by omega)).trans h.reserve
  apply le_trans _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left (B^3) hk) hs |>.trans_eq (by rw [← pow_succ,← pow_succ]))
  rw [Slope.charge,mul_pow 1000 65536]
  exact le_of_eq (by ring)

theorem alphabet (h : Settings p s B k c) (ht : t ≤ 7989*p)
    (hd : d ≤ B^(Slope.charge B t*(65536^t*k))) : d ≤ 2^(B^6) := by
  apply hd.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul,show B^6 = B*B^5 by rw [pow_succ']]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (letters h ht))

end LogRank.ThinRun
