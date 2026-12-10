import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Squared lookup probes for O6

Pairs of signed lookup probes give an explicit right inverse for their output
readout map. In the quadratic network the output weights enter linearly, so
this is the finite-dimensional surjectivity check for the output derivative
at any parameter containing these probe slots.
-/

open scoped BigOperators

namespace MAIS.O6SquareProbes

noncomputable section

variable {A B C : Type*} [DecidableEq A] [DecidableEq B]

private def oneHot {I : Type*} [DecidableEq I] (i a : I) : ℝ :=
  if i = a then 1 else 0

/-- One squared hidden response, with an explicit sign on the second lookup. -/
def probe (η sign : ℝ) (i : A) (j : B) (a : A) (b : B) : ℝ :=
  (η * oneHot i a + sign * η * oneHot j b) ^ 2

private theorem probe_sub (η : ℝ) (i a : A) (j b : B) :
    probe η 1 i j a b - probe η (-1) i j a b =
      (4 * η ^ 2) * (oneHot i a * oneHot j b) := by
  unfold probe
  ring

variable [Fintype A] [Fintype B]

/-- Output readout of two probe slots for each pair of input indices. -/
def readout (η : ℝ) (V : (A → B → C → ℝ) × (A → B → C → ℝ))
    (a : A) (b : B) (c : C) : ℝ :=
  ∑ i, ∑ j, (V.1 i j c * probe η 1 i j a b + V.2 i j c * probe η (-1) i j a b)

theorem readout_opposite_apply (η : ℝ) (w : A → B → C → ℝ) (a : A) (b : B) (c : C) :
    readout η (w, fun i j k => -w i j k) a b c = (4 * η ^ 2) * w a b c := by
  unfold readout
  calc
    _ = ∑ i, ∑ j, w i j c * ((4 * η ^ 2) * (oneHot i a * oneHot j b)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change w i j c * probe η 1 i j a b + -w i j c * probe η (-1) i j a b = _
      rw [← probe_sub η i a j b]
      ring
    _ = ∑ i, ∑ j, if i = a then if j = b then (4 * η ^ 2) * w i j c else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [oneHot, hi, hj, mul_comm]
    _ = _ := by simp

/-- Arbitrary output tensors can be synthesized by changing only the probe output columns. -/
theorem readout_surjective {η : ℝ} (hη : η ≠ 0) :
    Function.Surjective (readout (A := A) (B := B) (C := C) η) := by
  intro Y
  let w : A → B → C → ℝ := fun i j c => Y i j c / (4 * η ^ 2)
  refine ⟨(w, fun i j c => -w i j c), ?_⟩
  funext a b c
  rw [readout_opposite_apply]
  exact mul_div_cancel₀ (Y a b c) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hη))

end

theorem exists_zero_column_preserving_readout {I X Y : Type*} [Fintype I]
    (hidden : I → X → ℝ) (V : I → Y → ℝ) (t : I → ℝ) (i : I) (hti : t i ≠ 0)
    (hrel : ∀ x, ∑ j, t j * hidden j x = 0) :
    ∃ W : I → Y → ℝ, (∀ y, W i y = 0) ∧
      ∀ x y, (∑ j, W j y * hidden j x) = ∑ j, V j y * hidden j x := by
  refine ⟨fun j y => V j y - (V i y / t i) * t j, ?_, ?_⟩
  · intro y
    change V i y - (V i y / t i) * t i = 0
    rw [div_mul_cancel₀ _ hti, sub_self]
  · intro x y
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hrel x, mul_zero, sub_zero]

#print axioms readout_surjective
#print axioms exists_zero_column_preserving_readout

end MAIS.O6SquareProbes
