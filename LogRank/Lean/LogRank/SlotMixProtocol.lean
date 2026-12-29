module

public import LogRank.SlotMixSize

/-! The construction admits a protocol linear in the bit length of its actual real rank. -/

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

theorem binary (p : ℕ) : height (2^p) = p+1 := by
  rw [height,Nat.log_pow (by decide : 1 < 2)]

theorem height_limit (hn : 16 ≤ n) :
    height (limit n) ≤ 20*n := by
  have he : limit n ≤ 2^(45+4*n*4) := by
    rw [pow_add,pow_mul 2 (4*n)]
    exact (Nat.le_mul_of_pos_right (limit n) (pow_pos (by omega : 0 < n) 2)).trans (size_bound n)
  exact (height_mono he).trans ((binary _).trans_le (by omega))

theorem letters_rank (hn : 16 ≤ n) : letters n ≤ (commMatrix (exampleTable n)).rank := by
  have hl := large n
  by_contra! hr
  apply hard hn (show letters n ≤ letters n from le_rfl)
  apply Weave.match_budget (exampleTable n) (r := (commMatrix (exampleTable n)).rank)
    le_rfl (by omega) (m := 0) (n := 0) (by simp) (by simp)
  have he : 4 ≤ letters n := by omega
  norm_num
  nlinarith only [hr,Nat.mul_le_mul_right (letters n) he]

theorem protocol (hn : 16 ≤ n) :
    detCommComplexity (exampleTable n) ≤ 6*height (commMatrix (exampleTable n)).rank := by
  have hh := height_mono (letters_rank hn)
  rw [letters,binary] at hh
  have ht : height (slots n) ≤ 21+4*n+1 := by
    have hv : slots n ≤ 2^(21+4*n) := by
      rw [pow_add]
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans (slot_top n)
    exact (height_mono hv).trans_eq (binary _)
  apply (SlotLetters.comm_le (slots n) (4*n)).trans
  omega

end LogRank.SlotMix
