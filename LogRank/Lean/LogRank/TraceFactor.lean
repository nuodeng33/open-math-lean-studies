module

public import LogRank.PositiveRoots

/-! Trace cost of a rectangular factorization. Only a right
inverse on the range is needed, including when the product vanishes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

def mass (A : Matrix I J ℝ) : ℝ := (A * Aᵀ).trace

theorem mass_sum (A : Matrix I J ℝ) : mass A = ∑ i, ∑ j, (A i j)^2 := by
  simp only [mass,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem mass_nn (A : Matrix I J ℝ) : 0 ≤ mass A := by
  rw [mass_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem mass_trans (A : Matrix I J ℝ) : mass Aᵀ = mass A := by
  rw [mass,mass,transpose_transpose,trace_mul_comm]

theorem trace_cauchy (A B : Matrix I J ℝ) :
    (A * Bᵀ).trace^2 ≤ mass A * mass B := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × J))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simp only [mass_sum,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]
  simpa only [Fintype.sum_prod_type] using h

theorem mass_drop (X : Matrix J I ℝ) (h : (V*Vᵀ)*(V*Vᵀ) = V*Vᵀ) :
    mass (X*V) ≤ mass X := by
  have he : (V*Vᵀ)ᵀ = V*Vᵀ := by rw [transpose_mul,transpose_transpose]
  have hp := mass_nn (X-X*(V*Vᵀ))
  unfold mass at *
  have hk : X * (V*Vᵀ) * (V*Vᵀ) = X * (V*Vᵀ) := by rw [Matrix.mul_assoc,h]
  rw [transpose_sub,transpose_mul,he,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc (X*_),hk,sub_self,sub_zero,trace_sub] at hp
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X V Vᵀ]
  exact sub_nonneg.mp hp

theorem inherits (he : Aᵀ * A = P * P) (hr : P * R * P = P) :
    A * R * P = A := by
  suffices hw : A * R * P - A = 0 by exact sub_eq_zero.mp hw
  apply vanish
  have hz : Aᵀ * (A * R * P - A) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,he,
      Matrix.mul_assoc P P R,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc P R,hr,
      sub_self]
  rw [transpose_sub,transpose_mul,transpose_mul,Matrix.sub_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,hz,Matrix.mul_zero,Matrix.mul_zero,sub_self]

theorem charge (hp : P.PosSemidef) (he : Aᵀ * A = P * P)
    (X Y : Matrix J I ℝ) (h : A = Xᵀ * Y) : P.trace^2 ≤ mass X * mass Y := by
  classical
  obtain ⟨L,hl,hr,hcomm⟩ := inverse_range hp
  let V := A * L
  have hu : V * P = A := inherits he hr
  have hm : Aᵀ * V = P := by
    unfold V
    rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,hcomm,← Matrix.mul_assoc,hr]
  have hv : Vᵀ * V = L * P := by
    rw [show Vᵀ = L * Aᵀ by unfold V; rw [transpose_mul,hl],Matrix.mul_assoc,hm]
  have hi : (V*Vᵀ)*(V*Vᵀ) = V*Vᵀ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᵀ,hv,← Matrix.mul_assoc,
      ← hcomm,← Matrix.mul_assoc,hu]
  have ho := trace_cauchy (X*V) Y
  rw [trace_mul_comm,← Matrix.mul_assoc,show Yᵀ * X = Aᵀ by
    rw [h,transpose_mul,transpose_transpose],hm] at ho
  exact ho.trans (mul_le_mul_of_nonneg_right (mass_drop X hi) (mass_nn Y))

end LogRank.Angle
