import CubicBinary

namespace CubicBlocks

def pick : Bool → Block
  | true => Matrix.of ![![1,1,0], ![0,1,1], ![1,0,1]]
  | false => Matrix.of ![![1,0,1], ![1,1,0], ![0,1,1]]

def readBit (M : Block) : Bool := decide (M 0 1 = 1)

theorem read_pick (b : Bool) : readBit (pick b) = b := by
  cases b <;> rfl

theorem pick_valid (b : Bool) : Valid (pick b) 2 := by
  constructor
  · intro i j
    cases b <;> fin_cases i <;> fin_cases j <;> decide
  · intro i
    cases b <;> fin_cases i <;> simp [pick, Fin.sum_univ_three]
  · intro i
    cases b <;> fin_cases i <;> simp [pick, Fin.sum_univ_three]
  · have hh : ∀ i j, err (pick b) i j = 1 := by
      intro i j
      cases b <;> fin_cases i <;> fin_cases j <;>
        simp [pick, err, Matrix.mul_apply, Fin.sum_univ_three]
    exact fun i j k => (hh i j).trans (hh i k).symm

theorem ext3 {α : Sort*} {p q : Slot → α} (a : p 0 = q 0) (b : p 1 = q 1)
    (c : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem block_ext {M N : Block} (a : M 0 = N 0) (b : M 1 = N 1)
    (c : M 2 = N 2) : M = N := ext3 (p := M) (q := N) a b c

theorem exact_pick {M : Block} (h : Valid M 2) : M = pick (readBit M) := by
  have r0 := h.row 0
  have r1 := h.row 1
  have r2 := h.row 2
  have c0 := h.col 0
  have c1 := h.col 1
  rw [Fin.sum_univ_three] at r0 r1 r2 c0 c1
  have d0 := diag h 0
  have d1 := diag h 1
  have d2 := diag h 2
  rcases binary h 0 1 with b|b
  · have rd : readBit M = false := by simp [readBit,b]
    rw [rd]
    refine block_ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)
    all_goals simp [pick]; omega
  · have rd : readBit M = true := by simp [readBit,b]
    rw [rd]
    refine block_ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)
    all_goals simp [pick]; omega

theorem residue {M : Block} {d : ℤ} (h : Valid M d) : ∃ t : ℕ, d = 2 + 3*(t : ℤ) := by
  have p := minCost h
  have ht := factor h 0 0
  let k := d/3
  have w : d = 3*k ∨ d = 3*k+1 ∨ d = 3*k+2 := by unfold k; omega
  rcases w with w|w|w
  · rw [w] at ht
    ring_nf at ht
    omega
  · rw [w] at ht
    ring_nf at ht
    omega
  · exact ⟨k.toNat, by omega⟩

end CubicBlocks
