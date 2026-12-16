import MAISO4NullLine
import MAISO4Trace
import MAISO4Decouple

/-! # One excess: every unrestricted optimizer has exactly one circuit
Its distinct members have nonzero pairwise inner products; all remaining
columns are exact, unit, orthogonal singletons. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



theorem stress_formula {W : Net n m} {b : X m} {z : X m}
    (hS : 0 ≤ S) (hu : S ≤ 1) (h : optimum S 1 W b) (hk : nullLine W z)
    (i j : Fin m) :
    stress S W b i j + stress S W b j i = -2 * liveLoss S W b * z i * z j := by
  have he := O4RowEfficiency.corank_one_stress W (stress S W b + (stress S W b).transpose)
    z (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
    (matrix_stationary hS hu h) hk.2.2 hk.2.1 i j
  rw [Matrix.add_apply,Matrix.transpose_apply,Matrix.trace_add,Matrix.trace_transpose,
    stress_trace hS hu h] at he
  rw [he]; ring

theorem unique_block {W : Net n m} {b : X m}
    (hm : m = n + 1) (hS : 0 ≤ S) (hu : S < 1) (h : optimum S 1 W b) :
    ∃ z : X m, nullLine W z ∧
      (∀ x : X m, W.mulVec x = 0 → x ≠ 0 → Function.support x = Function.support z) ∧
      (∀ i j, i ≠ j → z i ≠ 0 → z j ≠ 0 → (W.transpose * W) i j ≠ 0) ∧
      (∀ i, (z i = 0 ↔ row S W b i = 0) ∧
        (z i = 0 → b i = 0 ∧ ∀ j, (W.transpose * W) i j = if j = i then 1 else 0)) ∧
      0 < liveLoss S W b ∧
      (∀ i j, stress S W b i j + stress S W b j i = -2 * liveLoss S W b * z i * z j) := by
  have hn : n < m := by omega
  have hp := proposition2 hn hS hu zero_le_one h
  have hl := live_positive hn hS hu h
  obtain ⟨z,hz⟩ := unit_kernel hm hp.1
  have he := stress_formula hS hu.le h hz
  refine ⟨z,hz,fun _ => minimal_relation hz,?_,?_,hl,he⟩
  · intro i j hij hi hj hg
    have h1 := stress_zero hS hu.le h hij hg
    have h2 := stress_zero hS hu.le h (Ne.symm hij) ((symmetry W j i).trans hg)
    have h3 := he i j
    rw [h1,h2,zero_add] at h3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl.ne') hi) hj) h3.symm
  · intro i
    have h1 : z i = 0 ↔ W.col i ∉ remaining W i :=
      ⟨supported_columns hz i,outside_support hz i⟩
    have h2 := h1.trans (hp.2 i).2.1
    exact ⟨h2,fun hi => (hp.2 i).2.2.mp (h2.mp hi)⟩

#print axioms stress_formula
#print axioms unique_block

end
end MAIS.O4.Rank
