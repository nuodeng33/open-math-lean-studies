module

public import LogRank.BoardUniform

/-! Parameters for doubly exponentially rare exceptional maps and quadratic cost on all remaining maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


open BlockLift

def scale (k : ℕ) := 16777216*k
def width (k : ℕ) := 2^(k+1)
abbrev Base (k : ℕ) := Indexed (64*scale k) (2^scale k)

theorem slack (hk : 128 ≤ k) : labelBits (width k) k ≤ 5*k := by
  rw [labelBits,width,height,Nat.log_pow (by decide)]
  omega

theorem room (hk : 128 ≤ k) : 2^63 * k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ _ k]
    have hh : (k+1)*(k+1) ≤ 2*(k*k) := by nlinarith
    exact (by nlinarith only [ih,hh])

theorem assigned (k : ℕ) : Fintype.card (Base k) = 2^(8192*scale k*scale k+scale k) := by
  simp only [Base,Indexed,Square,Letter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_fun]
  rw [show (2:ℕ)*2 = 2^2 by decide,← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

theorem fraction (hk : 128 ≤ k) :
    2^(2^k) * Fintype.card (Base k) ≤ 2^width k := by
  have hm : 8192*scale k*scale k + scale k ≤ 2^63 * k*k := by
    unfold scale
    nlinarith
  rw [assigned,← pow_add,width,pow_succ 2 k]
  apply Nat.pow_le_pow_right (by decide)
  have := hm.trans (room hk)
  omega

theorem cost (hk : 128 ≤ k) :
    2097152*(5*k) ≤ scale k ∧ width k * 4 * 2^(131331*scale k) ≤ 2^(131332*scale k) := by
  constructor
  · unfold scale;omega
  rw [width,show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold scale
  omega

end LogRank.Switchboard
