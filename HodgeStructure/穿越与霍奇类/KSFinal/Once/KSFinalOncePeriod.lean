import KSFinalOriginal
import KSFullEndpoint

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


open KSClifford

theorem mult_transpose {d : ℚ} (hd : d ≠ 0) {z : QMat} (hz : z ∈ multiplicity) :
    z.transpose ∈ (family hd).Z := by
  rw [← fixed_mult hd] at hz
  rw [Family.mem_Z]
  intro i
  apply ((family hd).τ_fixed i _).mpr
  have h : (eV d i).transpose * z = z * (eV d i).transpose :=
    ((system hd).τ_fixed (Fin.succ i) _).mp (((system hd).mem_Z _).mp hz (Fin.succ i))
  have h' := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose] at h'
  exact h'.symm

theorem mult_period (L : Type*) [Field L] [CharZero L]
    {d : ℚ} (hd : d ≠ 0) {z : QMat} (hz : z ∈ multiplicity) (x y : Fin 8 → L) :
    intertwines L d x y z.transpose :=
  centralPeriod L hd ⟨_,mult_transpose hd hz⟩ x y

/-- The very same rational coefficient pair works at every orthonormal
    frame, and all coefficient operators commute with the period generator.
    This asserts matrix identities, not algebraicity of a cycle. -/
theorem every_period (L : Type*) [Field L] [CharZero L] :
    ∃ B : TraceFrame multiplicity (tr ℚ KSFull.C) 4, ∀ d : ℚ, d ≠ 0 →
      (∀ a X, ordinary B (pos d) d a (source d a) X = omitPos d X) ∧
      (∀ X, ordinary B (pos d) d 1 observedQ X = omitPos d X) ∧
      (∀ X, X ∈ LinearMap.range (omitPos d) ↔
        ∃ v : Fin 8 → ℚ, X = ∑ i, v i • eV d i) ∧
      (∀ x y : Fin 8 → L, intertwines L d x y (pos d) ∧
        (∀ i, intertwines L d x y (B.b i).transpose ∧ intertwines L d x y (B.w i).transpose) ∧
        (vDot L d x x = 1 → vDot L d y y = 1 → vDot L d x y = 0 →
          periodV L d x y * periodV L d x y = -1 ∧
          Pure₂ (periodV L d x y) (base L actual.χ) ∧
          Pure₂ (periodV L d x y) (base L (pos d * actual.χ)) ∧
          Pure₄ (periodV L d x y) (fibre L).omega ∧
          Pure₄ (periodV L d x y) (zL L))) := by
  obtain ⟨B⟩ := dual_exists
  exact ⟨B,fun d hd => ⟨ordinary_eq B hd,ordinary_original B hd,eightRange hd,fun x y =>
    ⟨normalPeriod L d x y,fun i => ⟨mult_period L hd (B.hb i) x y,
      mult_period L hd (B.hw i) x y⟩,allFrames L d x y⟩⟩⟩

end Actual

end
end KSFinal
