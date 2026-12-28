module

public import LogRank.BlockTwistDelete
public import LogRank.BlockTwistWeight
public import LogRank.BlockTwistPrice

/-! Both colours have large covers after any local changes of sign.
Every independent product law still admits a large monochromatic rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

variable {n m d : ℕ}

theorem large_twist_aux (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (hd : 2^(131328*m+3) ≤ d+1) :
    Large (twist B u v) d := by
  have hg : Large (relation B) (2^(131328*m)) := (board_bounds B hn hm).2.2.2.2.2
  apply twist_large_of_large B u v hg
  rw [pow_add] at hd
  have hp : 0 < 2^(131328*m) := by positivity
  omega

theorem large_twist (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) :
    Large (twist B u v) (2^(131328*m+3)) :=
  large_twist_aux B hn hm u v (Nat.le_succ _)

theorem cheap_twist (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) :
    Light (twist B u v) (262656*m+6) := by
  have he : 2^(131328*m+3)-1+1 = 2^(131328*m+3) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  rw [show 262656*m+6 = 2*(131328*m+3) by omega]
  exact (large_twist_aux B hn hm u v he.symm.le).light he.le

end LogRank.BlockLift
