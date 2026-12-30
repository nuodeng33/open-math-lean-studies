import KSFinalDualBasis
import Mathlib.Data.Matrix.Basis

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

variable {r : ℕ} {Z : Subalgebra K A} {L : A →ₗ[K] K}


def ScalarCenter (Z : Subalgebra K A) : Prop :=
  ∀ z ∈ Z, (∀ x ∈ Z, x * z = z * x) → ∃ c : K, c • (1 : A) = z

open Forms

namespace Family
variable {N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)]
    (F : Family K I (Square K N))

theorem scalarCenter_even (hi : Fintype.card I % 2 = 0) : ScalarCenter F.Z := by
  intro z hz hh
  have hm (x : Square K N) : x*z = z*x := by
    conv_lhs => rw [← F.resolve hi x,Finset.sum_mul]
    conv_rhs => rw [← F.resolve hi x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_assoc,hh _ ((F.centralExpansion hi).symm x s).property,← mul_assoc]
    have hc := F.commute_letters z
      (fun i => (F.τ_fixed i _).mp ((F.mem_Z z).mp hz i)) s.toList
    rw [word,hc,mul_assoc]
  obtain ⟨r,hr⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
    (fun i j => show Commute (Matrix.single i j 1) z from hm _)
  exact ⟨r,(Algebra.algebraMap_eq_smul_one r).symm.trans hr⟩

omit [Invertible (2:K)] in
theorem matrix_nondegenerate (x : Square K N) (h : ∀ y, tr K N (y*x) = 0) : x = 0 := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro y
  rw [mul_zero,Matrix.trace_zero]
  exact h y

theorem matrixFrame (hi : Fintype.card I % 2 = 0) (hr : Module.finrank K F.Z = r) :
    Nonempty (TraceFrame F.Z (tr K N) r) :=
  F.hasFrame Matrix.trace_mul_comm hi matrix_nondegenerate hr

end Family

end
end KSFinal
