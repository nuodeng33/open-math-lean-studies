import KSFinalSfRepack

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {r : ℕ}

def stepMask (j : Tag r) (e : ℕ) : ℤ :=
  if (e<2*j.val ∧ e%2=0) ∨ (2*j.val≤e ∧ e%2=1) then 1 else 0

def skip (j : Tag r) : Value (depth r) := fun k => stepMask j k.1.val

theorem skip_test (j : Tag r) : Test (skip j) := by
  constructor
  · intro k
    unfold skip stepMask
    split <;> norm_num
  intro i k h
  have he := h.1
  unfold skip stepMask
  split_ifs <;> norm_num
  omega

theorem skip_rod (j : Tag r) (e : ℕ) (he : e<2*r+2) :
    score (skip j) (rod r e)=stepMask j e := by
  rw [rod,unit_score,skip,axis_level _ _ he]
  simp [multiplier]

theorem skip_hit (i j : Tag r) :
    score (skip j) (tile r i)=if i=j then 0 else 1 := by
  have hi : i.val<r+2 := i.isLt
  have hj : j.val<r+2 := j.isLt
  simp only [← Fin.val_inj]
  unfold tile
  split
  · rw [skip_rod _ _ (by omega)]
    unfold stepMask
    simp only [Nat.zero_mod,Nat.zero_ne_one,and_true,and_false,or_false]
    split_ifs <;> omega
  split
  · rw [skip_rod _ _ (by omega)]
    unfold stepMask
    split_ifs <;> omega
  rw [score_add,skip_rod _ _ (by omega),skip_rod _ _ (by omega)]
  unfold stepMask
  split_ifs <;> omega

variable {W : Tag r → Word}

theorem Family.read (h : Family r W) (i j : Tag r) :
    payoff (skip j) (W i)=if i=j then 0 else 1 := by
  rw [payoff_eq,(h i).2.2,skip_hit]

theorem Family.dropout (h : Family r W) (n : Tag r→ℕ) (j : Tag r) :
    payoff (skip j) (packet W n)+(n j:ℤ)=∑ i,(n i:ℤ) := by
  rw [packet,map_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun i => (n i:ℤ)) (Finset.mem_univ j),map_nsmul,h.read]
  simp only [ite_true,smul_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_nsmul,h.read,ite_eq_right (Finset.mem_erase.mp hi).1,nsmul_eq_mul,mul_one]

theorem Family.lower (h : Family r W) (n : Tag r→ℕ) {m : ℕ}
    (hm : Build (depth r) (packet W n) m) (j : Tag r) : (∑ i,n i)-n j≤m := by
  have ht := (le_abs_self _).trans (hm.lower (skip_test j))
  have he := h.dropout n j
  rw [payoff_eq,← Nat.cast_sum] at he
  omega

end Surface
end
end KSFinal
