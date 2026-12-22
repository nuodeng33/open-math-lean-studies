module

public import StructureCompetition.PencilSelection.FifthGap

/-!
# Two forced rows in a reduced twelve

SEVEN-FLAG.md §1. Row eleven follows from the aligned slope.
Rows ten and nine recover the nonconstant quartic. Its constant
is already zero. The residual octic has its seventh row determined
by its eighth row. This accounts for both omitted entries exactly.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {H L w : ℝ[X]} {V : Reg} {t : ℝ} {s : Finset ℝ} {k : ℕ}

theorem next_known (h : w ∈ alignedRows k t) (ht : t ∈ scalars s)
    (hw : w.coeff (4*k) ∈ scalars s) : w.coeff (4*k-1) ∈ scalars s := by
  rw [(aligned_iff.mp h).2]
  exact (scalars s).mul_mem ((scalars s).mul_mem ((scalars s).natCast_mem _) ht) hw

theorem leading_of_gap (hh : SameRow V 8 H) (hl : L ∈ alignedRows 1 t)
    (he : w-H*L ∈ alignedRows 2 t) (hw : w.coeff 12 = 1) : L.coeff 4 = 1 := by
  have hx := coeff_eq_zero_of_natDegree_lt ((aligned_iff.mp he).1.trans_lt
    (by decide : 4*2 < 12))
  rw [coeff_sub,hw,show 12 = 8+4 from rfl,
    coeff_mul_add_eq_of_natDegree_le hh.degree.le (aligned_iff.mp hl).1,hh.top,one_mul] at hx
  exact (sub_eq_zero.mp hx).symm

theorem rows_of_gap (hh : SameRow V 8 H) (hl : L ∈ alignedRows 1 t)
    (he : w-H*L ∈ alignedRows 2 t) :
    w.coeff 10 = L.coeff 2+H.coeff 7*L.coeff 3+H.coeff 6*L.coeff 4 ∧
    w.coeff 9 = L.coeff 1+H.coeff 7*L.coeff 2+H.coeff 6*L.coeff 3+H.coeff 5*L.coeff 4 := by
  have hd : L.natDegree ≤ 4 := (aligned_iff.mp hl).1
  have hx (n : ℕ) (hn : 8 < n) : w.coeff n = (H*L).coeff n := by
    rw [← sub_eq_zero,← coeff_sub,coeff_eq_zero_of_natDegree_lt ((aligned_iff.mp he).1.trans_lt hn)]
  rw [hx 10 (by decide),hx 9 (by decide),show 10 = 8+4-2 from rfl,
    show 9 = 8+4-3 from rfl,reverse_product hh.degree.le hd (by decide : 2 ≤ 8+4),
    reverse_product hh.degree.le hd (by decide : 3 ≤ 8+4)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,hh.top]

theorem known_quartic (hh : SameRow V 8 H) (hl : L ∈ alignedRows 1 t)
    (he : w-H*L ∈ alignedRows 2 t) (hw : w.coeff 12 = 1) (hz : L.coeff 0 = 0)
    (ht : t ∈ scalars s) (hk : Known s H) (h₁ : w.coeff 10 ∈ scalars s)
    (h₂ : w.coeff 9 ∈ scalars s) : Known s L := by
  have h4 : L.coeff 4 ∈ scalars s := by
    rw [leading_of_gap hh hl he hw]; exact (scalars s).one_mem
  have h3 : L.coeff 3 ∈ scalars s := next_known hl ht h4
  obtain ⟨ha,hb⟩ := rows_of_gap hh hl he
  have h2 : L.coeff 2 ∈ scalars s := by
    rw [show L.coeff 2 = w.coeff 10-H.coeff 6*L.coeff 4-H.coeff 7*L.coeff 3 by linarith only [ha]]
    exact (scalars s).sub_mem ((scalars s).sub_mem h₁ ((scalars s).mul_mem (hk _) h4))
      ((scalars s).mul_mem (hk _) h3)
  have h1 : L.coeff 1 ∈ scalars s := by
    rw [show L.coeff 1 = w.coeff 9-H.coeff 5*L.coeff 4-H.coeff 6*L.coeff 3-H.coeff 7*L.coeff 2
      by linarith only [hb]]
    exact (scalars s).sub_mem ((scalars s).sub_mem ((scalars s).sub_mem h₂
      ((scalars s).mul_mem (hk _) h4)) ((scalars s).mul_mem (hk _) h3))
      ((scalars s).mul_mem (hk _) h2)
  intro i
  by_cases hi : i ≤ 4
  · interval_cases i
    · rw [hz];exact (scalars s).zero_mem
    · exact h1
    · exact h2
    · exact h3
    exact h4
  rw [coeff_eq_zero_of_natDegree_lt ((aligned_iff.mp hl).1.trans_lt (by omega : 4*1 < i))]
  exact (scalars s).zero_mem

end
end StructureCompetition.PencilSelection
