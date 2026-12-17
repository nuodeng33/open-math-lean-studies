module

public import MAISO6SquareProbes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# O6 noncancelling modular-addition probes

The exact p²-unit identity reuses the existing positive square readout. The final
lemma certifies that positive total readout per unit precludes every nonempty
cancelling subset, independently of the width.
-/

open scoped BigOperators

namespace MAIS.O6Noncancelling

open MAIS.O6SquareProbes

noncomputable section

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

def target (i j c : G) : ℝ := if i + j = c then 1 else 0

def baseOutput (i j c : G) : ℝ := target i j c - 1 / ((Fintype.card G : ℝ) + 1)

theorem target_row_sum (i c : G) : (∑ j, target i j c) = 1 := by
  have he (j : G) : i + j = c ↔ j = -i + c := by
    constructor
    · intro h
      rw [← h, ← add_assoc, neg_add_cancel, zero_add]
    · intro h
      rw [h, ← add_assoc, add_neg_cancel, zero_add]
  simp [target, he]

theorem target_col_sum (j c : G) : (∑ i, target i j c) = 1 := by
  have he (i : G) : i + j = c ↔ i = c + -j := by
    constructor
    · intro h
      rw [← h, add_assoc, add_neg_cancel, add_zero]
    · intro h
      rw [h, add_assoc, neg_add_cancel, add_zero]
  simp [target, he]

theorem baseOutput_sum (i j : G) :
    (∑ c, baseOutput i j c) = 1 / ((Fintype.card G : ℝ) + 1) := by
  unfold baseOutput
  simp [Finset.sum_sub_distrib, target]
  have h0 : (Fintype.card G : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h0]
  ring

theorem base_fit {η : ℝ} (hη : η ^ 2 = 1 / 2) (a b c : G) :
    positiveReadout η (baseOutput (G := G)) a b c = target a b c := by
  rw [positiveReadout_apply, hη]
  have hr : (∑ j, baseOutput a j c) = 1 - (Fintype.card G : ℝ) /
      ((Fintype.card G : ℝ) + 1) := by
    simp [baseOutput, Finset.sum_sub_distrib, target_row_sum, div_eq_mul_inv]
  have hc : (∑ i, baseOutput i b c) = 1 - (Fintype.card G : ℝ) /
      ((Fintype.card G : ℝ) + 1) := by
    simp [baseOutput, Finset.sum_sub_distrib, target_col_sum, div_eq_mul_inv]
  rw [hr, hc, baseOutput]
  have h0 : (Fintype.card G : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h0]
  ring

/-- Every nonempty subset contributes strictly positively to the sum of output
coordinates at some input. Thus its function cannot vanish identically. -/
theorem no_cancelling_subset {I X C : Type*} [Fintype C]
    (hidden : I → X → ℝ) (readout : I → C → ℝ)
    (hn : ∀ i x, 0 ≤ hidden i x) (hpos : ∀ i, ∃ x, 0 < hidden i x)
    (hsum : ∀ i, 0 < ∑ c, readout i c) (S : Finset I) (hS : S.Nonempty) :
    ∃ x, 0 < ∑ c, ∑ i ∈ S, hidden i x * readout i c := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨x, hx⟩ := hpos i
  refine ⟨x, ?_⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hn j x) (hsum j).le)
    ⟨i, hi, mul_pos hx (hsum i)⟩

#print axioms baseOutput_sum
#print axioms base_fit
#print axioms no_cancelling_subset

end
end MAIS.O6Noncancelling
