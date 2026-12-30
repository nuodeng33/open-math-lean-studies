module

public import LogRank.BracketProfiles

/-! Explicit sample length independent of the number of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


def draws (r k : ℕ) := 16*r*power k

def probes (r s k : ℕ) := 2*draws r k*(2*(2*s))

theorem pow_bound (hk : k ≤ r) :
    power k ≤ 3*r^2 := by
  unfold power
  nlinarith only [hk,Nat.mul_le_mul hk hk]

theorem probes_bound (hk : k ≤ r) (hs : s ≤ r) :
    probes r s k ≤ 384*r^4 := by
  have hh := Nat.mul_le_mul (pow_bound hk) hs
  unfold probes draws
  nlinarith only [Nat.mul_le_mul_left r hh]

theorem economical (hr : 2 ≤ r) (hk : k ≤ r) (hp : 0 < k) (hs : s ≤ r) :
    (probes r s k+1)^power k < 2^draws r k := by
  have hh : probes r s k+1 ≤ 2^(9+4*r) := by
    have ht : 1 ≤ r^4 := Nat.one_le_pow 4 r (by omega)
    have he : r ≤ 2^r := (Nat.lt_two_pow_self (n := r)).le
    rw [pow_add,mul_comm 4 r,pow_mul]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 4))
    norm_num
    nlinarith only [ht,probes_bound hk hs]
  apply (Nat.pow_le_pow_left hh (power k)).trans_lt
  rw [← pow_mul,draws]
  apply Nat.pow_lt_pow_right (by decide)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold power;omega)

theorem room (r s k : ℕ) :
    probes r s k + k ≤ width (64*r) s k := by
  unfold probes draws width bits power
  ring_nf
  omega

end LogRank.Bracket
