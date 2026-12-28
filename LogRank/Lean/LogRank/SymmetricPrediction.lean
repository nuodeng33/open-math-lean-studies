module

public import LogRank.CreditMeter

/-! Transfer a symmetric prediction to the square root of a Gram
matrix. This remains valid if the square root has a nontrivial kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


theorem mass_diff (A B : Matrix I J ℝ) :
    mass (A-B) = mass A + mass B - 2*(A*Bᵀ).trace := by
  have ht : (B*Aᵀ).trace = (A*Bᵀ).trace := by
    rw [← trace_transpose (B*Aᵀ),transpose_mul,transpose_transpose]
  rw [mass,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,
    trace_sub,ht,mass,mass]
  ring

theorem cross_equal (hc : Cᵀ = C) (hd : Dᵀ = D) (hp : Pᵀ = P) :
    (P*C*(C*D)ᵀ).trace = (D*C*(C*P)ᵀ).trace := by
  rw [transpose_mul,transpose_mul,hc,hd,hp]
  rw [trace_mul_comm (P*C)]

theorem comm_mass (hc : Cᵀ = C) (hd : Dᵀ = D) :
    mass (C*D) = mass (D*C) := by
  rw [← mass_trans (C*D),transpose_mul,hc,hd]

theorem mixed_nonneg (hc : C.PosSemidef) (hd : Dᵀ = D) :
    0 ≤ (D*C*(C*D)ᵀ).trace := by
  classical
  obtain ⟨A,ha,he⟩ := root_exists hc
  have hm := mass_nn (A*D*A)
  rw [mass,transpose_mul,transpose_mul,sym ha,hd] at hm
  rw [transpose_mul,hd,sym hc,← he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  rw [trace_mul_comm _ A]
  simpa only [Matrix.mul_assoc] using hm

theorem symmetric_prediction (hc : C.PosSemidef) (hd : Dᵀ = D) (hp : Pᵀ = P) :
    mass (D*C-C*D) ≤ 2*mass (P*C-C*D) := by
  have hh := mixed_nonneg hc (show (P-D)ᵀ = P-D by rw [transpose_sub,hp,hd])
  rw [Matrix.sub_mul,Matrix.mul_sub,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,← cross_equal (sym hc) hd hp] at hh
  have ht := mass_nn (P*C-C*P)
  rw [mass_diff,comm_mass (sym hc) hp] at ht
  rw [mass_diff,mass_diff,comm_mass (sym hc) hd]
  linarith only [hh,ht]

theorem projection (M : Matrix I J ℝ) :
    ∃ U : Matrix J I ℝ, (M*U)ᵀ = M*U ∧ M*U*M = M := by
  classical
  obtain ⟨L,h,he,_⟩ := inverse_range (transpose_pos M)
  refine ⟨L*Mᵀ,?_,?_⟩
  · rw [transpose_mul,transpose_mul,transpose_transpose,h,Matrix.mul_assoc]
  have hv : Mᵀ*(M*(L*Mᵀ)*M-M) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Mᵀ M,he,sub_self]
  apply sub_eq_zero.mp
  apply vanish
  rw [transpose_sub,transpose_mul,transpose_mul,transpose_mul,transpose_transpose,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc _ _ (M*(L*Mᵀ)*M-M),hv,Matrix.mul_zero,sub_self]

end LogRank.Angle
