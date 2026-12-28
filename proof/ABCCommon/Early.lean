module

public import ABCCommon.Model

/-! Elementary row operations and the exact first two multiplications, including redundant steps. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma extendRow (hq : q ∈ W) (hv : V ≤ W) : addRow V q ≤ W :=
  sup_le hv (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq))

lemma sameRow (h : p-q ∈ V) : addRow V p = addRow V q := by
  apply le_antisymm
  · apply extendRow _ le_sup_left
    simpa [addRow] using (addRow V q).add_mem (oldRow h) (newRow V q)
  apply extendRow _ le_sup_left
  simpa [addRow] using (addRow V p).sub_mem (newRow V p) (oldRow h)

lemma scaleRow (ha : a ≠ 0) : addRow V (a • p) = addRow V p := by
  apply le_antisymm
  · exact extendRow ((addRow V p).smul_mem a (newRow V p)) le_sup_left
  apply extendRow _ le_sup_left
  simpa [ha,addRow] using (addRow V (a • p)).smul_mem a⁻¹ (newRow V _)

lemma entryOne : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
lemma entryX : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)

lemma Grow.input (h : Grow n V) : inputs ℝ ≤ V := by
  induction h with
  | start => exact le_rfl
  | step _ _ _ ih => exact ih.trans le_sup_left

lemma Grow.unit (h : Grow n V) : (1 : ℝ[X]) ∈ V := h.input entryOne
lemma Grow.indet (h : Grow n V) : (X : ℝ[X]) ∈ V := h.input entryX

lemma const_mem (h : (1 : ℝ[X]) ∈ V) (a : ℝ) : C a ∈ V := by
  simpa [smul_eq_C_mul] using V.smul_mem a h

lemma cMul (a : ℝ) (h : p ∈ V) : C a * p ∈ V := by
  rw [← smul_eq_C_mul];exact V.smul_mem a h

lemma grow_one : Grow 1 (addRow (inputs ℝ) (X^2)) := by
  rw [sq]
  exact Grow.start.step entryX entryX

lemma grow_E : Grow 2 E := by
  unfold E
  rw [show (X^4 : ℝ[X]) = X^2*X^2 by ring]
  exact grow_one.step (newRow _ _) (newRow _ _)

lemma oneE : (1 : ℝ[X]) ∈ E := grow_E.unit
lemma xE : (X : ℝ[X]) ∈ E := grow_E.indet
lemma x2E : (X^2 : ℝ[X]) ∈ E := oldRow (newRow _ _)
lemma x4E : (X^4 : ℝ[X]) ∈ E := newRow _ _
lemma quartE (d e : ℝ) : quart d e ∈ E :=
  E.add_mem (E.add_mem x4E (cMul d x2E)) (cMul e xE)

lemma mem_E (h : p.natDegree ≤ 4) (hz : p.coeff 3 = 0) : p ∈ E := by
  have eq : p = C (p.coeff 0) + C (p.coeff 1)*X + C (p.coeff 2)*X^2 + C (p.coeff 4)*X^4 := by
    ext i
    by_cases hi : i ≤ 4
    · interval_cases i <;> norm_num [coeff_X_pow,hz]
    simp [coeff_C,coeff_X_pow,coeff_X,show i ≠ 0 by omega,show i ≠ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 4 by omega,coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega : 4 < i))]
  rw [eq]
  exact E.add_mem (E.add_mem (E.add_mem (const_mem oneE _) (cMul _ xE)) (cMul _ x2E))
    (cMul _ x4E)

end
end MultiplicationBudget.ABCCommon
