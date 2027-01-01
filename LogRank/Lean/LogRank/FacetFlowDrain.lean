module

public import LogRank.CrossProbe
public import LogRank.ShrinkCovariance

/-! A contraction removes energy from a common test and from each of its dual vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


def drain (P : Matrix I J ℝ) : Matrix I I ℝ := 1 - P * Pᵀ

omit [Fintype I] in
theorem drain_sym (P : Matrix I J ℝ) : (drain P)ᵀ = drain P := by
  simp only [drain,transpose_sub,transpose_one,transpose_mul,transpose_transpose]

theorem drained (P : Matrix I J ℝ) (v : I → ℝ) :
    drain P *ᵥ v = v - P *ᵥ (Pᵀ *ᵥ v) := by
  rw [drain,sub_mulVec,one_mulVec,mulVec_mulVec]

theorem drain_le {P : Matrix I J ℝ} (hp : Contractive P) (v : I → ℝ) :
    test (drain P) v + test Pᵀ v ≤ v ⬝ᵥ v := by
  change en (drain P *ᵥ v) + _ ≤ _
  rw [drained,en_sub,adjoint]
  have h := hp (Pᵀ *ᵥ v)
  unfold test at h
  unfold en test
  linarith only [h]

theorem drain_short {P : Matrix I J ℝ} (hp : Contractive P) : Contractive (drain P) :=
  fun v => (le_add_of_nonneg_right (test_nonneg _ _)).trans (drain_le hp v)

theorem drain_apply {P : Matrix I J ℝ} {Q : Matrix Z I ℝ}
    (hp : Contractive P) (hq : Contractive Q) : Contractive (Q * drain P) := by
  intro v
  simp only [test,← mulVec_mulVec]
  exact (hq _).trans (drain_short hp _)

theorem drain_test {P : Matrix I J ℝ} (hp : Contractive P) (Q : Matrix Z I ℝ)
    (z : Z → ℝ) : test (Q * drain P)ᵀ z + test Pᵀ (Qᵀ *ᵥ z) ≤ test Qᵀ z := by
  rw [transpose_mul,drain_sym,test,← mulVec_mulVec]
  exact drain_le hp _

theorem drain_mass {P : Matrix I J ℝ} (hp : Contractive P) (Q : Matrix Z I ℝ) :
    Angle.mass (Q * drain P) + Angle.mass (Q * P) ≤ Angle.mass Q := by
  rw [← Angle.mass_trans,← Angle.mass_trans (Q * P),← Angle.mass_trans Q,
    transpose_mul,drain_sym,transpose_mul,mass_after,mass_after,mass_cols,← sum_add_distrib]
  exact sum_le_sum fun _ _ => drain_le hp _

end LogRank.FacetFlow
