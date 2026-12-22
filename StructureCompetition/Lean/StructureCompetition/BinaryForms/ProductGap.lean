module

public import StructureCompetition.BinaryForms.Adjacent

/-! A strict quadratic gap for every nonzero multiplier, obtained directly in the given coordinates. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d i : ℕ} {P : ℝ[X]}

def crossSlot (d : ℕ) (P : ℝ[X]) (i : ℕ) :=
  P.coeff (i+1) * (X*P).coeff i / (d.choose (i+1):ℝ)

theorem cross_sum (d : ℕ) (P : ℝ[X]) :
    pair d P (X^2*P) = ∑ i ∈ Finset.range d, crossSlot d P i := by
  rw [pair,sq,mul_assoc,Finset.sum_range_succ']
  simp [crossSlot,coeff_X_mul]

theorem slot_strict (hd : P.natDegree+2≤d) (hi : i<d) (hx : (X*P).coeff i ≠ 0) :
    2*crossSlot d P i < slot d (X*P) i + slot d (X*P) (i+2) := by
  have ha : (0:ℝ)<d.choose i := by exact_mod_cast Nat.choose_pos hi.le
  have hb : (0:ℝ)<d.choose (i+1) := by exact_mod_cast Nat.choose_pos hi
  by_cases hn : i+2≤d
  · have hc : (0:ℝ)<d.choose (i+2) := by exact_mod_cast Nat.choose_pos hn
    unfold crossSlot slot
    rw [coeff_X_mul _ (i+1)]
    exact adjacent_gap ha hb hc (choose_strict hn) hx
  have ha' : 0<slot d (X*P) i := div_pos (sq_pos_of_ne_zero hx) ha
  have hn' : d=i+1 := by omega
  have hzero : crossSlot d P i=0 := by
    unfold crossSlot
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i+1 by omega),zero_mul,zero_div]
  rw [hzero,mul_zero]
  exact add_pos_of_pos_of_nonneg ha' (slot_nonneg _ _ _)

theorem slot_weak (hd : P.natDegree+2≤d) (hi : i<d) :
    2*crossSlot d P i ≤ slot d (X*P) i + slot d (X*P) (i+2) := by
  by_cases hx : (X*P).coeff i=0
  · rw [crossSlot,hx,mul_zero,zero_div,mul_zero]
    exact add_nonneg (slot_nonneg _ _ _) (slot_nonneg _ _ _)
  exact (slot_strict hd hi hx).le

theorem product_gap (hd : P.natDegree+2≤d) (hn : P≠0) :
    pair d P (X^2*P)<energy d (X*P) := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤2 by norm_num)
  rw [cross_sum,Finset.mul_sum]
  apply lt_of_lt_of_le _ (shifted_slot d (X*P))
  apply Finset.sum_lt_sum
  · exact fun _ hi => slot_weak hd (Finset.mem_range.mp hi)
  have hi : P.natDegree+1<d := hd
  refine ⟨_,Finset.mem_range.mpr hi,slot_strict hd hi ?_⟩
  rw [coeff_X_mul,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

end
end StructureCompetition.BinaryForms
