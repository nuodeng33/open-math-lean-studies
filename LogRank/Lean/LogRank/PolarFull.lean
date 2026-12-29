module

public import LogRank.PolarFloor

/-! A hereditary fifteen-sixteenths patch costs at most a factor of three globally. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

theorem fifteen_aux (hp : Frequent f (15/16) (15/16) c) {d : ℕ}
    [Fintype X] [Fintype Y] (hd : (commMatrix f).rank < 2^(d+1)) : Computes f (c + 2*d) := by
  have he : 15/16 = 1-miss 4 := by norm_num [miss]
  rw [he] at hp
  apply (hp.amplify (by decide) d).protocol
  have ht : 2^(2^(d+1)) = (4:ℕ)^(2^d) := by
    rw [pow_succ' 2 d,pow_mul]
    rfl
  exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) hd).trans_eq ht).trans_le
    (Nat.le_mul_of_pos_left _ (by decide))

theorem fifteen [Fintype X] [Fintype Y] (hp : Frequent f (15/16) (15/16) c) :
    detCommComplexity f ≤ c + 2*min c (Nat.log 2 (commMatrix f).rank) := by
  apply (fifteen_aux hp _).cost_le
  rcases le_total c (Nat.log 2 (commMatrix f).rank) with he|he
  · rw [min_eq_left he]
    have hh : ((commMatrix f).rank:ℝ) < 2^(c+1) := by
      rw [pow_succ]
      linarith only [hp.rank,show 0 < (2:ℝ)^c by positivity]
    exact_mod_cast hh
  rw [min_eq_right he]
  exact lt_two_height _

end LogRank.Polar
