import KSFinalEightTarget

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


open Polynomial

/-- All operators here are evaluated on the original rational 32 by 32 table. -/
def extracts (d a : ℚ) (p : Polynomial ℚ) : Prop :=
  aeval (measure χ skew (source d a)) p * (adjoint χ skew).mask = wanted d

theorem agrees {d : ℚ} (hd : d ≠ 0) (a : ℚ) (p : Polynomial ℚ) :
    solves (system hd) χ skew 0 a p ↔ extracts d a p := by
  rw [solves,extracts,readWeight,source_eq hd,target hd]

theorem actual_law {d : ℚ} (hd : d ≠ 0) (a : ℚ) :
    ((∃ p, extracts d a p) ↔
      ¬ (a = -15 ∨ a = -13 ∨ a = -11 ∨ a = -9 ∨ a = 1)) ∧
    ((∃ p, extracts d a p) →
      (∃ q, extracts d a q ∧ q.natDegree = (rootsFor a).toFinset.card) ∧
      (∀ p, extracts d a p → (rootsFor a).toFinset.card ≤ p.natDegree)) := by
  have h := weight_law (system hd) χ skew (compatible hd) (by decide) (by decide) 0 a
  simp only [agrees hd,exactCost,source_eq hd,target hd] at h
  exact h

/-- A single marked line and the measured four-form recover the very same
    eight-axis projector with a unique optimal weight. -/
theorem rational_switch {d : ℚ} (hd : d ≠ 0) :
    ((∃ p, extracts d 0 p ∧ p.natDegree = 8) ∧ (∀ p, extracts d 0 p → 8 ≤ p.natDegree)) ∧
    (¬ ∃ p, extracts d 1 p) ∧ extracts d (-1) (reversing ℚ) ∧
    (∀ a p, extracts d a p → 4 ≤ p.natDegree) ∧
    (∀ a, (∃ p, extracts d a p ∧ p.natDegree = 4) ↔ a = -1) := by
  have h := unique_switch (system hd) χ skew (compatible hd) (by decide) (by decide) 0
  have hf := (agrees hd (-1) (reversing ℚ)).mp
    (signed_formula (system hd) χ skew (compatible hd) (by decide) (by decide) 0)
  simp only [agrees hd,exactCost,source_eq hd,target hd] at h
  exact ⟨h.1,h.2.1,hf,h.2.2.2⟩

/-- The signed optimal formula, evaluated on every original input.
    The transpose accounts for the different covariant conventions. -/
theorem recover_omit {d : ℚ} (hd : d ≠ 0) (x : QMat) :
    (aeval (measure χ skew (observedQ - (2:ℚ) • covariant (pos d) d))
      (reversing ℚ) ((adjoint χ skew).mask x.transpose)).transpose = omitPos d x := by
  have h := (rational_switch hd).2.2.1
  unfold extracts source at h
  rw [show (-1:ℚ)-1 = -2 by norm_num,neg_smul,← sub_eq_add_neg] at h
  rw [← mul_apply_eq_comp,h]
  change (omitPos d x.transpose.transpose).transpose.transpose = _
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose]

end Actual
end
end KSFinal
