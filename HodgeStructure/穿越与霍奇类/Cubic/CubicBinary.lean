import CubicLocal

namespace CubicBlocks

variable {M : Block}

theorem binary (h : Valid M 2) (i j : Slot) : M i j = 0 ∨ M i j = 1 := by
  have p := h.pos i j
  have le : M i j ≤ 2 := by
    rw [← h.row i]
    exact Finset.single_le_sum (f := fun k => M i k)
      (fun k _ => h.pos i k) (Finset.mem_univ j)
  by_contra hb
  have v : M i j = 2 := by omega
  have other (k : Slot) (hk : k ≠ j) : M i k = 0 := by
    have r : ∑ a ∈ ({k,j} : Finset Slot), M i a ≤ 2 := by
      rw [← h.row i]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => h.pos i a)
    rw [Finset.sum_pair hk] at r
    have pp := h.pos i k
    omega
  have hs := atMin h i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hs
  · by_cases ij : i = j
    · subst j
      rw [v, ite_eq_left rfl] at hs
      omega
    · rw [v, ite_eq_right ij] at hs
      omega
  · intro k _ hk
    rw [other k hk, zero_mul]

theorem noReturn (h : Valid M 2) (i j : Slot) (hij : i ≠ j) :
    M i j + M j i ≤ 1 := by
  have le : ∑ a ∈ ({i,j} : Finset Slot), M i a * M a i ≤ M i i := by
    calc
      _ ≤ ∑ a, M i a * M a i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => mul_nonneg (h.pos i a) (h.pos a i))
      _ = M i i := by rw [← Matrix.mul_apply, atMin h, ite_eq_left rfl, add_zero]
  rw [Finset.sum_pair hij] at le
  rcases binary h i i with hi|hi <;>
    rcases binary h i j with hj|hj <;> rw [hi,hj] at le <;>
    have := binary h j i <;> omega

theorem diag (h : Valid M 2) (i : Slot) : M i i = 1 := by
  have r0 := h.row 0
  have r1 := h.row 1
  have r2 := h.row 2
  rw [Fin.sum_univ_three] at r0 r1 r2
  have n0 := noReturn h 0 1 (by decide)
  have n1 := noReturn h 1 2 (by decide)
  have n2 := noReturn h 2 0 (by decide)
  have b0 := binary h 0 0
  have b1 := binary h 1 1
  have b2 := binary h 2 2
  have e0 : M 0 0 = 1 := by omega
  have e1 : M 1 1 = 1 := by omega
  have e2 : M 2 2 = 1 := by omega
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

end CubicBlocks
