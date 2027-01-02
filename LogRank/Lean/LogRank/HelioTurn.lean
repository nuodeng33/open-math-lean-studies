module

public import LogRank.HelioBase

/-! Compression of the turned physical tensor, with independent input and output matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

variable {V : Matrix I J ℝ} {M : Matrix I (I × I) ℝ} {H D B : Matrix I I ℝ}
    {C : Matrix J I ℝ}

theorem rotate_eq (M : Matrix I (I × I) ℝ) (V : Matrix I J ℝ) (C : Matrix J I ℝ)
    (D H : Matrix I I ℝ) :
    Exchange.turn ((V*C)ᵀ * M * kronecker D H) =
      Dᵀ * Exchange.turn (Vᵀ * M) * kronecker H C := by
  apply Exchange.triple_ext
  intro y z x
  rw [Exchange.turn_dot,transpose_mul,Matrix.mul_assoc Cᵀ,← mulVec_mulVec,kron_tens,
    ← mulVec_mulVec,adjoint Cᵀ,transpose_transpose]
  conv => rhs; rw [← mulVec_mulVec,kron_tens,← mulVec_mulVec,adjoint Dᵀ,
    transpose_transpose,Exchange.turn_dot]

theorem Rotation.left (h : Rotation V M) (hd : Cost (Dᵀ * V) a) (ha : 0 ≤ a) :
    Cost (Dᵀ * Exchange.turn (Vᵀ * M)) (8*a) := by
  suffices hh : Cost (Dᵀ * Exchange.turn (Vᵀ * M))ᵀ (8*a) by
    simpa only [transpose_transpose] using hh.transp (by positivity)
  intro x
  rw [transpose_mul,transpose_transpose,← mulVec_mulVec,mul_assoc]
  have he := hd.transp ha x
  rw [transpose_mul,transpose_transpose,← mulVec_mulVec] at he
  exact (h (D *ᵥ x)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem Rotation.turn (h : Rotation V M) (he : V*C = B)
    (hd : Cost (Dᵀ * V) a) (hc : Cost C b) (hh : Moment.Contractive H)
    (ha : 0 ≤ a) :
    Cost (Exchange.turn (Bᵀ * M * kronecker D H)) (8*a*b) := by
  rw [← he,rotate_eq]
  simpa only [one_mul] using
    (h.left hd ha).comp ((cost_one hh).kron hc zero_le_one) (by positivity)

end LogRank.Helio
