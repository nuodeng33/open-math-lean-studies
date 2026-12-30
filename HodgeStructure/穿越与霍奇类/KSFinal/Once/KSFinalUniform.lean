import KSFinalOneRead

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- Constructed from the fixed table without a projection oracle. -/
def multiplicity : Subalgebra ℚ QMat := (system one_ne_zero).Z

theorem rank_mult {d : ℚ} (hd : d ≠ 0) : Module.finrank ℚ (system hd).Z = 4 :=
  ((system hd).nine_center χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i)) (by decide) (by decide)).1

theorem mult_incl {d : ℚ} (hd : d ≠ 0) : multiplicity ≤ (system hd).Z := by
  intro z hz
  have hh (i : Axis) : (axes 1 i).transpose * z = z * (axes 1 i).transpose :=
    ((system one_ne_zero).τ_fixed i z).mp (((system one_ne_zero).mem_Z _).mp hz i)
  have he : (eqAxis 0).transpose * z = z * (eqAxis 0).transpose := by
    simpa [axes,pos] using hh 0
  have hf : (eqAxis 3).transpose * z = z * (eqAxis 3).transpose := by
    simpa [axes,eV,companion] using hh (Fin.succ 0)
  rw [Family.Z,Subalgebra.mem_centralizer_iff,Set.forall_mem_range]
  intro i
  change (axes d i).transpose * z = z * (axes d i).transpose
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) i
  · simp only [axes,pos,Fin.cons_zero,Matrix.transpose_add,Matrix.transpose_smul,
      add_mul,mul_add,smul_mul_assoc,mul_smul_comm,he,hf]
  · simp only [axes,eV,companion,Fin.cons_succ,Fin.cons_zero,Matrix.transpose_add,
      Matrix.transpose_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,he,hf]
  · simpa only [axes,eV,Fin.cons_succ] using hh (Fin.succ (Fin.succ l))

theorem fixed_mult {d : ℚ} (hd : d ≠ 0) : (system hd).Z = multiplicity := by
  have hi : multiplicity.toSubmodule ≤ (system hd).Z.toSubmodule := mult_incl hd
  have hh : Module.finrank ℚ multiplicity.toSubmodule =
      Module.finrank ℚ (system hd).Z.toSubmodule :=
    (rank_mult one_ne_zero).trans (rank_mult hd).symm
  exact Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hi hh).symm

theorem dual_exists : Nonempty (TraceFrame multiplicity (tr ℚ KSFull.C) 4) :=
  ((system one_ne_zero).nine_center χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible one_ne_zero i))
    (by decide) (by decide)).2.2

theorem once_rational (B : TraceFrame multiplicity (tr ℚ KSFull.C) 4) {d : ℚ}
    (hd : d ≠ 0) (a : ℚ) :
    oneRead χ skew B (pos d).transpose d a (source d a) = wanted d := by
  have ht : ∀ B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4,
      oneRead χ skew B (pos d).transpose d a (source d a) = wanted d := by
    intro B'
    have h := one_read (system hd) χ skew (compatible hd) (by decide) (by decide) 0 a B'
    rw [source_eq hd,target hd] at h
    exact h
  rw [fixed_mult hd] at ht
  exact ht B

/-- A single pair of rational bases, valid over the whole d-family for
    every weight and every input of the original table. -/
theorem simultaneous :
    ∃ B : TraceFrame multiplicity (tr ℚ KSFull.C) 4, ∀ d : ℚ, d ≠ 0 → ∀ a : ℚ, ∀ x : QMat,
      (oneRead χ skew B (pos d).transpose d a (source d a) x.transpose).transpose =
        omitPos d x := by
  obtain ⟨B⟩ := dual_exists
  refine ⟨B,fun d hd a x => ?_⟩
  rw [once_rational B hd]
  change (omitPos d x.transpose.transpose).transpose.transpose = _
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose]

end Actual

end
end KSFinal
