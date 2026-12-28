module

public import LogRank.SampleOverlap

/-! Transport a contraction through the two empirical square roots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

open Angle

theorem Contractive.mass (A : Matrix I I ℝ) {D : Matrix J I ℝ} (hd : Contractive D) :
    Angle.mass (D*A) ≤ Angle.mass A := by
  rw [← mass_trans,← mass_trans A,mass_sum,mass_sum]
  apply sum_le_sum
  intro i _
  simpa only [test,dotProduct,sq,transpose_apply,Matrix.mul_apply,mulVec,col_apply] using hd (A.col i)

theorem covariance_mass (A : Matrix I I ℝ) (D : Matrix J I ℝ)
    (he : A * Aᵀ = covariance w U) :
    mass (D*A) = avg U (fun y => test D (w y)) := by
  have hh (j : J) :
      (D * covariance w U * Dᵀ) j j =
        avg U (fun y => (D j ⬝ᵥ w y)^2) := by
    rw [← covariance_test,Matrix.mul_apply]
    change ((D j ᵥ* covariance w U) ⬝ᵥ D j) = _
    rw [dotProduct_mulVec]
  rw [mass,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D A,he,trace]
  simp only [diag_apply,hh,← avg_sum]
  simp only [test,dotProduct,sq,mulVec]

theorem mass_pair (A B : Matrix I J ℝ) :
    mass A ≤ 2 * mass B + 2 * mass (A-B) := by
  simp only [mass_sum,Finset.mul_sum,← sum_add_distrib,Matrix.sub_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    linarith only [sq_nonneg (A i j-2*B i j)]

variable [DecidableEq I]

def roots (A : Spectrum w U) := diagonal fun i => √(A.val i)

theorem root_pair (A : Spectrum w U) :
    (A.frame * roots A) * (A.frame * roots A)ᵀ = covariance w U := by
  rw [transpose_mul,roots,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc A.frame,
    diagonal_mul_diagonal,A.diag]
  simp only [mul_self_sqrt (A.nonneg _)]

theorem mass_ortho (A B : Matrix I I ℝ) (h : Aᵀ * A = 1) :
    mass (A*B) = mass B := by
  rw [mass,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,
    trace_mul_comm A,Matrix.mul_assoc,h,Matrix.mul_one,mass]

theorem gap_cost (A : Spectrum w U) (B : Spectrum w V) :
    mass (B.frame * roots B * turn A B - A.frame * roots A) = gap A B := by
  have he : B.frame * turn A B = A.frame := by
    rw [turn,← Matrix.mul_assoc,B.right,Matrix.one_mul]
  have ht : B.frame * roots B * turn A B - A.frame * roots A =
      B.frame * (roots B * turn A B - turn A B * roots A) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc B.frame (turn A B),he]
  rw [ht,mass_ortho _ _ B.left,mass_sum,gap,roots,roots]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem test_gap (A : Spectrum w U) (B : Spectrum w V)
    (D : Matrix J I ℝ) (hd : Contractive D) :
    avg V (fun y => test D (w y)) ≤ 2 * avg U (fun y => test D (w y)) + 2 * gap A B := by
  let X := B.frame * roots B * turn A B
  let Y := A.frame * roots A
  have hv : X * Xᵀ = covariance w V := by
    unfold X
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (turn A B),
      turn_right,Matrix.one_mul,root_pair]
  have hu : Y * Yᵀ = covariance w U := root_pair A
  rw [← covariance_mass X D hv,← covariance_mass Y D hu]
  apply (mass_pair (D*X) (D*Y)).trans
  rw [← Matrix.mul_sub]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((hd.mass _).trans_eq (gap_cost A B)) (by norm_num))

end LogRank.Moment
