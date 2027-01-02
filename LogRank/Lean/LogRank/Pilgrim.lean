module

public import LogRank.PilgrimHeight

/-! An explicit common scale for the variable-precision matching argument. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pilgrim

open MatchScale

theorem scale {d q n p t e : ℕ} (hn : 8 ≤ n) (hd : 16 ≤ d)
    (hdn : d ≤ 16*n) (hq : 1 ≤ q) (hqd : q ≤ d) (hdq : d ≤ 16*q^2)
    (hp : 2^(4096*n) ≤ p) (he : e ≤ 2^15*n^2*p)
    (ht : 2^(2^40*n^2*p) ≤ t) : Nacre.Scale d q e t := by
  have hdn' : d ≤ 32*n := by omega
  refine ⟨hq,hqd,room hn hd hdn' hp ht,room hn (by omega) (by omega) hp ht,
    factor d,factor_pos d,?_,fit d,depth hn hd hdn' hq hdq hp he ht⟩
  calc
    _ ≤ 8*d*factor d := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 256*(8*d*factor d) := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ length d := fit d
    _ ≤ p := length_le_p hn hdn' hp
    _ ≤ t := (reserve hn ht).2

end LogRank.Pilgrim
