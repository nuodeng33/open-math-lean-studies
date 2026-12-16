import ParityIsolationDiv
/-! # The exact clipped top arithmetic progression, including (p=0). -/
noncomputable section
namespace MAIS.CoinLine.ParityIsolation
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def topHeight {U : Hidden} (P : Primitive U) (j : ℕ) : ℤ :=
  P.z+P.sign*P.b*j-P.a*L

theorem top_range {U : Hidden} (P : Primitive U) :
    (∑ i : Site, topTerm P i) = ∑ j ∈ range L, max (topHeight P j) 0 := by
  rw [Fintype.sum_prod_type]
  let t : Fin L := ⟨0,by decide⟩
  rw [sum_eq_single t]
  · rw [←Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    have h0 : c (t,i) = L := ((encoded (t,i)).2.2.2.2).mp rfl
    have hp : p (t,i) = i.val := by unfold p; rw [h0,if_pos i.isLt]
    rw [topTerm,if_pos h0, height, hp,h0,topHeight]
  · intro i _ hi
    have hzero : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hnot : c (i,j) ≠ L := fun h => hzero (((encoded (i,j)).2.2.2.2).mpr h)
    exact if_neg hnot
  · intro h
    exact (h (mem_univ t)).elim

theorem top_cut_sign {U : Hidden} (P : Primitive U) {i : Site}
    (hi : g U i = 0) (hc : c i < L) :
    (P.sign = 1 → topHeight P 0 < 0) ∧
    (P.sign = -1 → topHeight P L < 0) := by
  have hheight : height P i = 0 := by
    rw [height_cast P] at hi
    exact_mod_cast ((mul_eq_zero.mp hi).resolve_left P.lambda_pos.ne')
  have ha : (0:ℤ) < P.a := by exact_mod_cast P.a_pos
  have hb : (0:ℤ) < P.b := by exact_mod_cast P.b_pos
  have hcoin : (0:ℤ) < (L:ℤ)-c i := sub_pos.mpr (by exact_mod_cast hc)
  have hp : (0:ℤ) ≤ p i := Int.natCast_nonneg _
  have hpL : (0:ℤ) ≤ (L:ℤ)-p i := sub_nonneg.mpr (by exact_mod_cast (encoded i).1)
  constructor <;> intro hs <;> unfold topHeight <;> unfold height at hheight
  · rw [hs] at hheight ⊢
    push_cast at *
    nlinarith only [hheight,mul_pos ha hcoin,mul_nonneg hb.le hp]
  · rw [hs] at hheight ⊢
    push_cast at *
    nlinarith only [hheight,mul_pos ha hcoin,mul_nonneg hb.le hpL]

#print axioms top_range
#print axioms top_cut_sign


end MAIS.CoinLine.ParityIsolation
