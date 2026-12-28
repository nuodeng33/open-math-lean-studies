module

public import LogRank.PowerThreshold

/-! Polynomial bounds on the feature and auxiliary alphabet sizes.
The exponents can depend on the fixed number of rounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


def keys (d c : ℕ) := c*d+1
def jump (d c : ℕ) := c+2*keys d c+1
def setup (d c : ℕ) := keys d c + keys d (jump d c) + c + 1

theorem word_price (hb : 1 ≤ b) (hd : d+1 ≤ b) (hz : n ≤ b^c) :
    (d+1) * max 1 n ^ d ≤ b^keys d c := by
  rw [keys,pow_succ,pow_mul,Nat.mul_comm _ b]
  exact Nat.mul_le_mul hd
    (Nat.pow_le_pow_left (max_le (Nat.one_le_pow _ _ hb) hz) _)

theorem width_step (hb : 2 ≤ b) (hz : n ≤ b^c) (hw : m ≤ b^keys d c) :
    n + m*m ≤ b^jump d c ∧ m*n ≤ b^jump d c := by
  have hb' : 0 < b := by omega
  let z := c+2*keys d c
  have hn : n ≤ b^z := hz.trans (Nat.pow_le_pow_right hb' (by unfold z; omega))
  have hm : m*m ≤ b^z := by
    apply le_trans (Nat.mul_le_mul hw hw)
    rw [← pow_add]
    exact Nat.pow_le_pow_right hb' (by unfold z; omega)
  constructor
  · apply le_trans (Nat.add_le_add hn hm)
    rw [← Nat.mul_two]
    exact (Nat.mul_le_mul_left _ hb).trans_eq (pow_succ b z).symm
  apply le_trans (Nat.mul_le_mul hw hz)
  rw [← pow_add]
  exact Nat.pow_le_pow_right hb' (by unfold jump; omega)

theorem stage_volume (hb : 2 ≤ b) (hI : j ≤ b^c) (hK : k ≤ b^(keys d c))
    (hL : m ≤ b^(keys d (jump d c))) :
    k*(m*j) ≤ b^setup d c := by
  apply le_trans (Nat.mul_le_mul hK (Nat.mul_le_mul hL hI))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold setup; omega)

def roundsSize (d : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | t+1,c => roundsSize d t (jump d c)

theorem jump_mono (d c : ℕ) : c ≤ jump d c := by unfold jump; omega

end LogRank.Rounds
