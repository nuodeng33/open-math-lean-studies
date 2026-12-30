import KSFinalEquivariance
import KSFinalSharpFour

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



/-- The exact four rational period tests suffice to specify every allowed
    simultaneous coefficient. -/
def fourBackground (d : ℚ) :=
  Algebra.adjoin ℚ ({P | P = (adjoint χ skew).ρ ∨ P = (tr ℚ KSFull.C).smulRight 1 ∨
    ∃ z, fourPass d z.transpose ∧
      (P = LinearMap.mulLeft ℚ z ∨ P = LinearMap.mulRight ℚ z)} : Set O)

theorem four_background (L : Type*) [Field L] [CharZero L] {d : ℚ} (hd : d ≠ 0) :
    fourBackground d = background L d := by
  simp only [fourBackground,background,allLetters,four_iff L hd]

/-- A fixed target in the original Frobenius metric. The first two
    experiments have equal risk, the marker reduces it to one half,
    and an additional read then gives an exact identity. -/
theorem joint_cost {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    ((∃ A ∈ plain, euclidean.within A (wanted d) e) ↔ max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A ∈ unmarked, euclidean.within A (wanted d) e) ↔ max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A : QMat → QMat, equivariant A ∧ nonlinearError A d e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A ∈ fourBackground d, euclidean.within A (wanted d) e) ↔ (2:ℚ)⁻¹ ≤ e) ∧
    (∃ U ∈ fourBackground d, ∃ V ∈ fourBackground d,
      wanted d = U * (measure χ skew observedQ + V)) ∧
    (∃ B : TraceFrame multiplicity (tr ℚ KSFull.C) 4, ∀ X : QMat,
      ordinary B (pos d) d 1 observedQ X = omitPos d X) := by
  rw [four_background ℚ hd]
  obtain ⟨h0,h1,h2,h3,h4⟩ := four_costs ℚ hd e he
  exact ⟨h0,h1,(nonlinear_threshold hd e he).2,h2,h3,h4⟩

/-- The extension by the simultaneous coefficients is not inferred from
    the target. The probes are fixed before the input and the estimator. -/
theorem probes_and_recovery (L : Type*) [Field L] [CharZero L] {d : ℚ} (hd : d ≠ 0) :
    (∀ z, fourPass d z ↔ universal L d z) ∧
    (∀ m : ℕ, m < 4 → ∀ x y : Fin m → Vec8,
      ∃ z : QMat, (∀ i, intertwines ℚ d (x i) (y i) z) ∧ ¬universal L d z) ∧
    (∀ e : ℚ, 0 ≤ e → ((∃ A ∈ fourBackground d, euclidean.within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e)) ∧
    (∃ U ∈ fourBackground d, ∃ V ∈ fourBackground d,
      wanted d = U * (measure χ skew observedQ + V)) := by
  obtain ⟨⟨_,hh⟩,ht⟩ := minimum_four L hd
  exact ⟨hh,ht,fun e he => (joint_cost hd e he).2.2.2.1,
    (joint_cost hd 0 le_rfl).2.2.2.2.1⟩

end Actual

end
end KSFinal
