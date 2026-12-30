import KSFinalAllPeriods

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (L : Type*) [Field L] [CharZero L]

/-- The allowed coefficient maps are defined directly by all periods.
    Transpose converts the original table to the convention of oneRead. -/
def allLetters (d : ℚ) : Set (Module.End ℚ QMat) :=
  {P | P = (adjoint χ skew).ρ ∨ P = (tr ℚ KSFull.C).smulRight 1 ∨
    ∃ z, universal L d z.transpose ∧
      (P = LinearMap.mulLeft ℚ z ∨ P = LinearMap.mulRight ℚ z)}

def background (d : ℚ) := Algebra.adjoin ℚ (allLetters L d)

theorem background_eq {d : ℚ} (hd : d ≠ 0) :
    background L d = (system hd).zeroReads χ skew 0 := by
  unfold background Family.zeroReads
  congr 1
  ext P
  simp only [allLetters,Family.coefficients,Set.mem_ofPred_eq,shared_period_iff L hd]

/-- No unqualified geometric lower bound is asserted. The expression
    algebra, its simultaneous coefficient class and the unique kind of
    paid input are fixed in this theorem. -/
theorem exact_read {d : ℚ} (hd : d ≠ 0) (a : ℚ) :
    wanted d ∉ background L d ∧
      ∃ U ∈ background L d, ∃ V ∈ background L d,
        wanted d = U * (measure χ skew (source d a) + V) := by
  have h := (system hd).one_is_exact χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i))
    (by decide) (by decide) 0 a
  rw [Family.oneUse,readWeight,source_eq hd,target hd,← background_eq L hd] at h
  exact h

theorem exact_original {d : ℚ} (hd : d ≠ 0) :
    wanted d ∉ background L d ∧
      ∃ U ∈ background L d, ∃ V ∈ background L d,
        wanted d = U * (measure χ skew observedQ + V) := by
  simpa only [source,sub_self,zero_smul,add_zero] using exact_read L hd 1

end Actual

end
end KSFinal
