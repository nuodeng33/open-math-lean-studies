import KSFinalHlRoad

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {r : ℕ}

theorem index_step {i j : Key (r+2)} (h : Up i j) :
    pathIndex j=pathIndex i+1 ∨ pathIndex i=pathIndex j+1 := by
  have he := h.1
  have hi := i.1.isLt
  have hj := j.1.isLt
  by_cases hz : i.1.val=0
  · unfold pathIndex
    split_ifs <;> omega
  have hm : (2:ℕ)∣2^i.1.val := dvd_pow_self _ hz
  have hp : i.2.val%2=j.2.val%2 := by rw [← h.2,Nat.mod_mod_of_dvd _ hm]
  unfold pathIndex
  split_ifs <;> omega

def shade (j : Tag r) : Value (r+2) := fun i => stepMask j (pathIndex i)

theorem shade_valid (j : Tag r) : Test (shade j) := by
  constructor
  · intro k
    unfold shade stepMask
    split <;> norm_num
  intro i k h
  have he := index_step h
  unfold shade stepMask
  split_ifs <;> norm_num
  omega

def spot (r e : ℕ) : Value (r+2) := unit (road r e) false
def piece (r : ℕ) (i : Tag r) :=
  if i.val=0 then spot r 0 else if i.val=r+1 then spot r (2*r+1)
  else spot r (2*i.val-1)+spot r (2*i.val)
def domino (r : ℕ) (i : Fin (r+1)) :=
  spot r (2*i.val)+spot r (2*i.val+1)

theorem shade_spot (j : Tag r) (e : ℕ) (he : e<2*r+2) :
    score (shade j) (spot r e)=stepMask j e := by
  rw [spot,unit_score,shade,path_index _ _ (by omega)]
  simp [multiplier]

theorem shade_piece (i j : Tag r) :
    score (shade j) (piece r i)=if i=j then 0 else 1 := by
  have hi : i.val<r+2 := i.isLt
  have hj : j.val<r+2 := j.isLt
  simp only [← Fin.val_inj]
  unfold piece
  split
  · rw [shade_spot _ _ (by omega)]
    unfold stepMask
    simp only [Nat.zero_mod,Nat.zero_ne_one,and_true,and_false,or_false]
    split_ifs <;> omega
  split
  · rw [shade_spot _ _ (by omega)]
    unfold stepMask
    split_ifs <;> omega
  rw [score_add,shade_spot _ _ (by omega),shade_spot _ _ (by omega)]
  unfold stepMask
  split_ifs <;> omega

end Helly
end
end KSFinal
