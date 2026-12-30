import KSFinalInvariantLine

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem repeated_threshold {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    (∃ A ∈ unmarked, euclidean.within A (wanted d) e) ↔
      Energy.factor d / 2 ≤ e :=
  (null_model hd).exact unmarked no_cross e he

theorem plain_threshold {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    (∃ A ∈ plain, euclidean.within A (wanted d) e) ↔
      Energy.factor d / 2 ≤ e :=
  (null_model hd).exact plain (fun A ha => no_cross A (plain_le ha)) e he

variable (L : Type*) [Field L] [CharZero L]

theorem plain_background {d : ℚ} (hd : d ≠ 0) : plain ≤ background L d := by
  rw [background_eq L hd]
  apply Algebra.adjoin_mono
  intro P h
  rcases h with rfl|rfl|⟨z,hz,hz'⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨z,?_,hz'⟩)
    apply Family.shared_Z
    rw [fixed_mult hd]
    exact hz

theorem four_costs {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    ((∃ A ∈ plain, euclidean.within A (wanted d) e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A ∈ unmarked, euclidean.within A (wanted d) e) ↔
      max |d| |d|⁻¹ / 2 ≤ e) ∧
    ((∃ A ∈ background L d, euclidean.within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e) ∧
    (∃ U ∈ background L d, ∃ V ∈ background L d,
      wanted d = U * (measure χ skew observedQ + V)) ∧
    (∃ B : TraceFrame multiplicity (tr ℚ KSFull.C) 4, ∀ X : QMat,
      ordinary B (pos d) d 1 observedQ X = omitPos d X) := by
  obtain ⟨B⟩ := dual_exists
  exact ⟨plain_threshold hd e he,repeated_threshold hd e he,ordinary_threshold L hd e he,
    (exact_original L hd).2,B,ordinary_original B hd⟩

theorem strict_improvement {d : ℚ} (hd : 1 < d) :
    (∃ A ∈ background L d, euclidean.within A (wanted d) (2:ℚ)⁻¹) ∧
    ¬∃ A ∈ unmarked, euclidean.within A (wanted d) (2:ℚ)⁻¹ := by
  have h : d ≠ 0 := by linarith
  rw [ordinary_threshold L h _ (by norm_num),repeated_threshold h _ (by norm_num)]
  have hh : d ≤ Energy.factor d := le_trans (le_abs_self d) (le_max_left _ _)
  exact ⟨le_rfl,by linarith⟩

end Actual

end
end KSFinal
