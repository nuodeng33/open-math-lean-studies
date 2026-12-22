module

public import StructureCompetition.PencilSelection.Residues

/-!
# Recover the selected seven entries of a centered square

PAIR-OBSTRUCTION.md §3. At the ninth drop a centered octic square
has no contribution from the constant term of either factor.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {H S Q : ℝ[X]}

theorem MonicBlock.square (h : MonicBlock 2 H) : MonicBlock 4 (H*H) := by
  refine ⟨aligned_mul (i := 2) (j := 2) (by decide) (by decide) h.1 h.1,?_⟩
  rw [show 4*4 = 4*2+4*2 from rfl,coeff_mul_add_eq_of_natDegree_le h.degree.le h.degree.le,
    h.2,one_mul]

theorem MonicBlock.read_square (h : MonicBlock 2 H) :
    readSquare (H*H) = (readHalf H).squared := by
  have hd : H.natDegree ≤ 8 := h.degree.le
  have ht : H.coeff 8 = 1 := h.2
  have hc : H.coeff 7 = 0 := h.next
  have hz := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 8 < 9))
  dsimp only [readSquare,readHalf,HalfRows.squared]
  congr 1
  · rw [show 14 = 8+8-2 from rfl,
      reverse_product hd hd (by decide : 2 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc]
    ring
  · rw [show 13 = 8+8-3 from rfl,
      reverse_product hd hd (by decide : 3 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc]
    ring
  · rw [show 12 = 8+8-4 from rfl,
      reverse_product hd hd (by decide : 4 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc]
    ring
  · rw [show 11 = 8+8-5 from rfl,
      reverse_product hd hd (by decide : 5 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc]
    ring
  · rw [show 10 = 8+8-6 from rfl,
      reverse_product hd hd (by decide : 6 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc]
    ring
  · rw [show 9 = 8+8-7 from rfl,
      reverse_product hd hd (by decide : 7 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc]
    ring
  · rw [show 7 = 8+8-9 from rfl,
      reverse_product hd hd (by decide : 9 ≤ 8+8)]
    norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,ht,hc,hz]
    ring

theorem MonicBlock.read_quartic (h : MonicBlock 4 S) (hq : MonicBlock 1 Q) :
    readOdd (S*Q) = (readSquare S).timesQ (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) := by
  have hd : S.natDegree ≤ 16 := h.degree.le
  have he : Q.natDegree ≤ 4 := hq.degree.le
  have ht : S.coeff 16 = 1 := h.2
  have hc : S.coeff 15 = 0 := h.next
  have hr (n : ℕ) := quartic_coeff hq (headSeries 16 S) n
  simp only [← head_mul hd he,head_coeff] at hr
  dsimp only [readOdd,readSquare,OddRows.timesQ]
  congr 1
  · simpa [reversed_index,ht,hc] using hr 2
  · simpa [reversed_index,ht,hc] using hr 3
  · simpa [reversed_index,ht,hc] using hr 4
  · simpa [reversed_index,ht,hc] using hr 5
  · simpa [reversed_index,ht,hc] using hr 6
  · simpa [reversed_index,ht,hc] using hr 7
  · simpa [reversed_index,ht,hc] using hr 9

end
end StructureCompetition.PencilSelection
