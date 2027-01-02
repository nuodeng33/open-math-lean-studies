module

public import LogRank.PilgrimRoom

/-! Cancel the coupled denominator before comparing the rank cost with the large base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pilgrim

open MatchScale
variable {d q n p e t : ℕ}

theorem rank_share (hd : 16 ≤ d) (hdq : d ≤ 16*q^2)
    (he : e ≤ 2^15*n^2*p) :
    length d * (2*(e/(q*factor d))) ≤ 2^32*n^2*p*q := by
  calc
    _ ≤ (4096*(16*q^2)*factor d)*(2*(e/(q*factor d))) :=
      Nat.mul_le_mul_right _ ((repay hd).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdq)))
    _ = 131072*q*((q*factor d)*(e/(q*factor d))) := by ring
    _ ≤ 131072*q*(2^15*n^2*p) :=
      Nat.mul_le_mul_left _ ((Nat.mul_div_le _ _).trans he)
    _ = _ := by ring

theorem depth (hn : 8 ≤ n) (hd : 16 ≤ d) (hdn : d ≤ 32*n)
    (hq : 1 ≤ q) (hdq : d ≤ 16*q^2) (hp : 2^(4096*n) ≤ p)
    (he : e ≤ 2^15*n^2*p) (ht : 2^(2^40*n^2*p) ≤ t) :
    2^(MatchScale.height d (e/(q*factor d)+1)) ≤ t^q := by
  apply le_trans _ (Nat.pow_le_pow_left ht q)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [MatchScale.height,show 2*(e/(q*factor d)+1)+4*d+2 =
    2*(e/(q*factor d))+(4*d+4) by omega,Nat.mul_add]
  refine (Nat.add_le_add (rank_share hd hdq he)
    ((overhead hn hdn hp).trans (Nat.le_mul_of_pos_right _ hq))).trans ?_
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 2^32+256 ≤ 2^40)))

end LogRank.Pilgrim
