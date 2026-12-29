module

public import LogRank.ErasureCriterion
public import LogRank.PeriodHalve

/-! An orthonormal frame of the true column space preserves its nuclear norm exactly and contracts the residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

open Module

variable [Fintype X] [Fintype Y] [Fintype I]

theorem contract [DecidableEq I] (U : Matrix I X ℝ) (hu : U*Uᵀ = 1)
    (M : Matrix X Y ℝ) : mass (U*M) ≤ mass M := by
  let Q := Uᵀ * U
  have he : Qᵀ = Q := by unfold Q;rw [transpose_mul,transpose_transpose]
  have hi : Q * Q = Q := by
    unfold Q
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ,hu,Matrix.mul_one]
  have hs := mass_drop (V := Q) Mᵀ (by rw [he,hi,hi])
  rw [← mass_trans,transpose_mul]
  apply le_trans _ (hs.trans_eq (mass_trans M))
  apply le_of_eq
  rw [mass,mass,transpose_mul,transpose_mul,he,transpose_transpose,
    Matrix.mul_assoc,Matrix.mul_assoc Mᵀ Q,← Matrix.mul_assoc Q Q,hi]
  simp only [Q,Matrix.mul_assoc]

omit [Fintype I] in
theorem frame (M : Matrix X Y ℝ) :
    ∃ (m : ℕ) (U : Matrix (Fin m) X ℝ), m = M.rank ∧ U*Uᵀ = 1 ∧
      nuclear (U*M) = nuclear M := by
  let V := Submodule.span ℝ (Set.range M.col)
  obtain ⟨F⟩ := Angle.frameOfSpace V
  refine ⟨_,F.Bᵀ,finrank_span_range_col _,by rw [transpose_transpose];exact Periods.orthonormal F,?_⟩
  have hm : F.B * (F.Bᵀ*M) = M := by
    rw [← Matrix.mul_assoc]
    ext x y
    exact congrFun (F.fix (v := M.col y) (Submodule.subset_span (Set.mem_range_self y))) x
  rw [← Volume.trans,← Volume.trans M]
  apply nuclear_gram
  rw [transpose_transpose,transpose_transpose,transpose_mul,transpose_transpose,Matrix.mul_assoc,hm]

end LogRank.Spectrum
